import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Absorption
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Extended.RoundSphere
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SignedChart
import Canon.Other.Proofs.TQFT.Extended.Transport

/-!
# Embedded manifolds as signed submanifolds

The image of an oriented manifold without boundary under a smooth embedding with injective
differentials is a signed submanifold, the manifold being mapped to its space by an orientation
preserving diffeomorphism; for a single sign no orientation is needed. Signed submanifolds through
which one oriented manifold maps with the same map to the ambient space have the same signs there.

## Main definitions

* `SignedSubmanifold.negSigns`: the same submanifold with all signs negated.

## Main results

* `SignedSubmanifold.hasSign_iff_of_preservesOrientationAt`
* `SignedSubmanifold.agreeOn_of_preservesOrientationAt`
* `SignedSubmanifold.preservesOrientationAt_of_hasSign`
* `SignedSubmanifold.exists_of_isEmbedding`
* `SignedSubmanifold.exists_of_isEmbedding_of_unique`
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- The same submanifold with all signs negated. -/
def negSigns (P : SignedSubmanifold ℤˣ d V) : SignedSubmanifold ℤˣ d V where
  carrier := P.carrier
  HasSign p v a := P.HasSign p v (-a)
  isSubmanifold := P.isSubmanifold
  isTangentFrame h := P.isTangentFrame h
  existsUnique_hasSign hv := by
    obtain ⟨a, ha, hu⟩ := P.existsUnique_hasSign hv
    exact ⟨-a, by simpa using ha, fun b hb ↦ by rw [← hu _ hb, neg_neg]⟩
  hasSign_of_det_pos h hA := P.hasSign_of_det_pos h hA
  hasSign_of_det_neg h hA := by simpa using P.hasSign_of_det_neg h hA
  eventually_hasSign h := P.eventually_hasSign h

/-- The point of the negated submanifold at a point. -/
def negSignsPoint (P : SignedSubmanifold ℤˣ d V) (p : P.Space) : P.negSigns.Space := p

theorem preservesOrientationAt_negSignsPoint (P : SignedSubmanifold ℤˣ d V) (p : P.Space) :
    PreservesOrientationAt (-P.orientation) P.negSigns.orientation P.negSignsPoint p := by
  have hd : differential (𝓡 d) (𝓡 d) P.negSignsPoint p = ContinuousLinearMap.id ℝ _ :=
    mfderiv_id (I := 𝓡 d) (M := P.Space) (x := p)
  have hs : P.negSigns.frameSign (P.negSignsPoint p) = -P.frameSign p := by
    rw [eq_comm, neg_eq_iff_eq_neg]
    exact hasSign_unique (P.hasSign_stdFrame p) (P.negSigns.hasSign_stdFrame (P.negSignsPoint p))
  show PreservesOrientation _ ((-P.orientation).orient p) _
  rw [ManifoldOrientation.neg_orient, orientation_orient, orientation_orient,
    neg_signedOrientation, preservesOrientation_signedOrientation_iff, hs, hd]
  exact .inl ⟨by rw [show (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).toLinearMap =
    LinearMap.id from rfl, LinearMap.det_id]; exact one_pos, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {o : ManifoldOrientation I X} {x : X}

/-- The sign of a frame is the same in two signed submanifolds through which an oriented manifold
maps, near a point, with the same map to the ambient space and preserving orientation. -/
theorem hasSign_iff_of_preservesOrientationAt {P P' : SignedSubmanifold ℤˣ d V}
    {g : X → P.Space} {g' : X → P'.Space}
    (heq : P.incl ∘ g =ᶠ[𝓝 x] P'.incl ∘ g') (hgs : MDifferentiableAt I (𝓡 d) g x)
    (hgs' : MDifferentiableAt I (𝓡 d) g' x) (hg : PreservesOrientationAt o P.orientation g x)
    (hg' : PreservesOrientationAt o P'.orientation g' x) (w : Fin d → V) (a : ℤˣ) :
    P.HasSign (P.incl (g x)) w a ↔ P'.HasSign (P.incl (g x)) w a := by
  have key : ∀ {P P' : SignedSubmanifold ℤˣ d V} {g : X → P.Space} {g' : X → P'.Space},
      P.incl ∘ g =ᶠ[𝓝 x] P'.incl ∘ g' → MDifferentiableAt I (𝓡 d) g x →
      MDifferentiableAt I (𝓡 d) g' x → PreservesOrientationAt o P.orientation g x →
      PreservesOrientationAt o P'.orientation g' x →
      P.HasSign (P.incl (g x)) w a → P'.HasSign (P.incl (g x)) w a := by
    intro P P' g g' heq hgs hgs' hg hg' h
    have hb : Bijective (differential I (𝓡 d) g x) := PreservesOrientation.bijective hg
    set L := LinearEquiv.ofBijective (differential I (𝓡 d) g x).toLinearMap hb
    set T := (differential I (𝓡 d) g' x).toLinearMap ∘ₗ L.symm.toLinearMap
    have hT : ∀ u, P'.tangentMap (g' x) (T u) = P.tangentMap (g x) u := fun u ↦ by
      have h1 := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, V))
      rw [mfderiv_comp x ((P.contMDiff_incl _).mdifferentiableAt (by simp)) hgs,
        mfderiv_comp x ((P'.contMDiff_incl _).mdifferentiableAt (by simp)) hgs'] at h1
      have h2 := DFunLike.congr_fun h1 (L.symm u)
      exact h2.symm.trans (congrArg (P.tangentMap (g x)) (L.apply_symm_apply u))
    have hTo : PreservesOrientation T (P.orientation.orient (g x))
        (P'.orientation.orient (g' x)) := by
      refine PreservesOrientation.of_comp_right
        (A := (differential I (𝓡 d) g x).toLinearMap) hg ?_
      rw [show T ∘ₗ (differential I (𝓡 d) g x).toLinearMap =
        (differential I (𝓡 d) g' x).toLinearMap from LinearMap.ext fun v ↦
          congrArg (differential I (𝓡 d) g' x) (L.symm_apply_apply v)]
      exact hg'
    rw [orientation_orient, orientation_orient, preservesOrientation_signedOrientation_iff] at hTo
    obtain ⟨-, hli, hspan⟩ := P.isTangentFrame h
    choose v hv using fun i ↦ P.exists_tangentMap_eq (hspan i)
    set A := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ v
    have hAb : ∀ i, A (EuclideanSpace.basisFun (Fin d) ℝ i) = v i := fun i ↦ by
      rw [← OrthonormalBasis.coe_toBasis, Basis.constr_basis]
    have hvli : LinearIndependent ℝ v := by
      refine LinearIndependent.of_comp (P.tangentMap (g x)).toLinearMap ?_
      rwa [show ⇑(P.tangentMap (g x)).toLinearMap ∘ v = w from funext hv]
    have hA : LinearMap.det A ≠ 0 := fun h0 ↦ by
      have : Injective A := by
        rw [← LinearMap.ker_eq_bot]
        refine LinearMap.ker_eq_bot'.2 fun u hu ↦ ?_
        rw [Basis.constr_apply_fintype] at hu
        exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext_elem fun i ↦ by
          simpa using Fintype.linearIndependent_iff.1 hvli _ hu i
      exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 this)
    have hTd : LinearMap.det T ≠ 0 := hTo.elim (fun h ↦ h.1.ne') fun h ↦ h.1.ne
    have hw : (fun i ↦ P.tangentMap (g x) (A (EuclideanSpace.basisFun (Fin d) ℝ i))) = w :=
      funext fun i ↦ by rw [hAb, hv]
    have h1 := P.hasSign_tangentMap_comp (g x) A hA
    rw [hw] at h1
    have h2 := P'.hasSign_tangentMap_comp (g' x) (T ∘ₗ A)
      (by rw [LinearMap.det_comp]; exact mul_ne_zero hTd hA)
    simp only [LinearMap.comp_apply, hT, hw, LinearMap.det_comp] at h2
    rw [show P'.incl (g' x) = P.incl (g x) from heq.self_of_nhds.symm] at h2
    convert h2 using 1
    rw [hasSign_unique h h1]
    rcases hTo with ⟨hTp, hs⟩ | ⟨hTn, hs⟩ <;> rcases hA.lt_or_gt with hAn | hAp
    · rw [if_neg hAn.not_gt, if_neg (mul_neg_of_pos_of_neg hTp hAn).not_gt, hs]
    · rw [if_pos hAp, if_pos (mul_pos hTp hAp), hs]
    · rw [if_neg hAn.not_gt, if_pos (mul_pos_of_neg_of_neg hTn hAn), hs, neg_neg]
    · rw [if_pos hAp, if_neg (mul_neg_of_neg_of_pos hTn hAp).not_gt, hs]
  refine ⟨key heq hgs hgs' hg hg', fun h ↦ ?_⟩
  have he := heq.self_of_nhds
  simp only [comp_apply] at he
  rw [he] at h ⊢
  exact key heq.symm hgs' hgs hg' hg h

/-- Signed submanifolds with the same points over an open set agree there if at each of these
points an oriented manifold maps through both with the same map, preserving orientation. -/
theorem agreeOn_of_preservesOrientationAt {P P' : SignedSubmanifold ℤˣ d V} {U : Set V}
    (hU : IsOpen U)
    (hmem : ∀ q ∈ U, q ∈ P.carrier ↔ q ∈ P'.carrier)
    (h : ∀ q ∈ U, q ∈ P.carrier → ∃ (x : X) (g : X → P.Space) (g' : X → P'.Space),
      P.incl (g x) = q ∧ P.incl ∘ g =ᶠ[𝓝 x] P'.incl ∘ g' ∧ MDifferentiableAt I (𝓡 d) g x ∧
      MDifferentiableAt I (𝓡 d) g' x ∧ PreservesOrientationAt o P.orientation g x ∧
      PreservesOrientationAt o P'.orientation g' x) :
    AgreeOn U P P' := by
  refine agreeOn_of_hasSign hU hmem fun q hq hqP ↦ ?_
  obtain ⟨x, g, g', rfl, heq, hgs, hgs', hg, hg'⟩ := h q hq hqP
  exact ⟨_, _, P.hasSign_stdFrame (g x), (hasSign_iff_of_preservesOrientationAt heq hgs hgs'
    hg hg' _ _).1 (P.hasSign_stdFrame (g x))⟩

/-- An oriented manifold mapping, near a point, with the same map into two signed submanifolds
which give the same sign to the frames there preserves orientation into both or into neither. -/
theorem preservesOrientationAt_of_hasSign {P P' : SignedSubmanifold ℤˣ d V}
    {g : X → P.Space} {g' : X → P'.Space} (hdim : finrank ℝ E = d)
    (heq : P.incl ∘ g =ᶠ[𝓝 x] P'.incl ∘ g') (hgs : MDifferentiableAt I (𝓡 d) g x)
    (hgs' : MDifferentiableAt I (𝓡 d) g' x) (hg : PreservesOrientationAt o P.orientation g x)
    (h : ∀ w a, P.HasSign (P.incl (g x)) w a → P'.HasSign (P.incl (g x)) w a) :
    PreservesOrientationAt o P'.orientation g' x := by
  have hb : Bijective (differential I (𝓡 d) g' x) := by
    have hinj : Injective (differential I (𝓡 d) g' x).toLinearMap := fun u v huv ↦ by
      refine (PreservesOrientation.bijective hg).1 (P.injective_tangentMap (g x) ?_)
      have h1 := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, V))
      rw [mfderiv_comp x ((P.contMDiff_incl _).mdifferentiableAt (by simp)) hgs,
        mfderiv_comp x ((P'.contMDiff_incl _).mdifferentiableAt (by simp)) hgs'] at h1
      exact (DFunLike.congr_fun h1 u).trans
        ((congrArg (P'.tangentMap (g' x)) huv).trans (DFunLike.congr_fun h1 v).symm)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hdim])).1 hinj⟩
  refine (preservesOrientationAt_or_neg (o := o) (o' := P'.orientation) hb).resolve_right
    fun hneg ↦ ?_
  have hnd : MDifferentiableAt (𝓡 d) (𝓡 d) P'.negSignsPoint (g' x) :=
    (P'.negSigns.contMDiff_of_incl P'.contMDiff_incl).mdifferentiableAt (by simp)
  have h1 := P.hasSign_stdFrame (g x)
  have h2 : P'.negSigns.HasSign (P.incl (g x)) (P.stdFrame (g x)) (P.frameSign (g x)) :=
    (hasSign_iff_of_preservesOrientationAt (P' := P'.negSigns) (g' := P'.negSignsPoint ∘ g')
      heq hgs (hnd.comp x hgs') hg
      ((P'.preservesOrientationAt_negSignsPoint _).comp hneg hnd hgs') _ _).1 h1
  have h4 : P.frameSign (g x) = -P.frameSign (g x) := hasSign_unique (h _ _ h1) h2
  rcases Int.units_eq_one_or (P.frameSign (g x)) with ha | ha <;> rw [ha] at h4 <;>
    exact absurd h4 (by decide)


/-- A signed model of the image of an embedded manifold near an interior point, with the map
into it; the sign of one of its frames may be chosen. -/
theorem exists_localImage {ε : Type*} [InvolutiveNeg ε] (a : ε) (hdim : finrank ℝ E = d)
    {F : X → V} (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (hemb : IsEmbedding F)
    (hd : ∀ x, Injective (differential I 𝓘(ℝ, V) F x)) (hx : I.IsInteriorPoint x) :
    ∃ (N : SignedSubmanifold ε d V) (g : X → N.Space) (Ω : Set V), IsOpen Ω ∧ F x ∈ Ω ∧
      ∀ y, F y ∈ Ω → N.incl ∘ g =ᶠ[𝓝 y] F ∧ ContMDiffAt I (𝓡 d) ∞ g y ∧
        ∀ q ∈ Ω, q ∈ N.carrier ↔ q ∈ range F := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨Φ, hxΦ, -⟩ := isLocalDiffeomorphAt_extChartAt hx
  have hTd : finrank ℝ (Fin d → ℝ) = finrank ℝ E := by simp [hdim]
  set T : (Fin d → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hTd
  set D := T ⁻¹' Φ.target
  have hD : IsOpen D := Φ.open_target.preimage T.continuous
  have hψ : ∀ z ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℝ) I ∞
      (fun z ↦ Φ.toPartialEquiv.symm (T z)) z := fun z hz ↦
    (T.toDiffeomorph.isLocalDiffeomorph z).comp (g := Φ.toPartialEquiv.symm) I X
      ⟨Φ.symm, hz, fun _ _ ↦ rfl⟩
  set G : (Fin d → ℝ) → V := fun z ↦ F (Φ.toPartialEquiv.symm (T z))
  set c : SubmanifoldChart d D :=
    { domain := D, source := D, param := id, coord := id, isOpen_domain := hD
      isOpen_source := hD, contDiffOn_param := contDiffOn_id, contDiffOn_coord := contDiffOn_id
      param_mem := fun z hz ↦ ⟨hz, hz⟩, coord_mem := fun z hz ↦ hz
      coord_param := fun z _ ↦ rfl, param_coord := fun z _ ↦ rfl }
  set M₀ := c.toSigned (Subset.refl D) a
  have hG : ContDiffOn ℝ ∞ G M₀.carrier := fun z hz ↦
    (contMDiffAt_iff_contDiffAt.1 (hF.contMDiffAt.comp z (hψ z hz).contMDiffAt)).contDiffWithinAt
  obtain ⟨N₀, hN₀, -, -⟩ := M₀.exists_image (f := G)
    (g := fun q ↦ T.symm (Φ.toPartialEquiv (invFun F q))) hG
    (fun z hz w _ hw ↦ by
      have hz' : z ∈ D := hz
      rw [show M₀.carrier = D from rfl, fderivWithin_of_mem_nhds (hD.mem_nhds hz'),
        ← mfderiv_eq_fderiv,
        show G = F ∘ fun z ↦ Φ.toPartialEquiv.symm (T z) from rfl,
        mfderiv_comp z (hF.mdifferentiable (by simp) _)
          ((hψ z hz').mdifferentiableAt (by simp))] at hw
      exact (bijective_differential (hψ z hz') (by simp)).1
        ((hd _ (hw.trans (map_zero _).symm)).trans (map_zero _).symm))
    (fun z hz ↦ by
      show T.symm (Φ.toPartialEquiv (invFun F (F _))) = z
      rw [leftInverse_invFun hemb.injective, Φ.toPartialEquiv.right_inv hz, T.symm_apply_apply])
    (by
      refine T.symm.continuous.comp_continuousOn (Φ.contMDiffOn_toFun.continuousOn.comp
        (f := invFun F) ?_ ?_)
      · rw [continuousOn_iff_continuous_domRestrict]
        refine hemb.isInducing.continuous_iff.2 ?_
        refine continuous_subtype_val.congr fun q ↦ ?_
        obtain ⟨z, -, hz⟩ := q.2
        show q.1 = F (invFun F q.1)
        rw [← hz, leftInverse_invFun hemb.injective]
      · rintro _ ⟨z, hz, rfl⟩
        rw [leftInverse_invFun hemb.injective]
        exact Φ.toPartialEquiv.map_target hz)
  have hOmem : ∀ y, y ∈ Φ.source → F y ∈ N₀.carrier := fun y hy ↦ by
    rw [hN₀]
    refine ⟨T.symm (Φ.toPartialEquiv y), ?_, ?_⟩
    · show T (T.symm _) ∈ Φ.target
      rw [T.apply_symm_apply]
      exact Φ.toPartialEquiv.map_source hy
    · show F (Φ.toPartialEquiv.symm (T (T.symm _))) = F y
      rw [T.apply_symm_apply, Φ.toPartialEquiv.left_inv hy]
  set p₀ := N₀.point (F x) (hOmem x hxΦ)
  set g₀ : X → N₀.Space := fun y ↦ N₀.pointNear p₀ (F y)
  have hg₀ : ∀ y ∈ Φ.source, N₀.incl ∘ g₀ =ᶠ[𝓝 y] F ∧ ContMDiffAt I (𝓡 d) ∞ g₀ y := by
    intro y hy
    have he : N₀.incl ∘ g₀ =ᶠ[𝓝 y] F := mem_of_superset (Φ.open_source.mem_nhds hy)
      fun z hz ↦ N₀.incl_pointNear p₀ (hOmem z hz)
    exact ⟨he, N₀.contMDiffAt_of_incl (hF.contMDiffAt.congr_of_eventuallyEq he)⟩
  obtain ⟨Ω, hΩ, hΩO⟩ := hemb.isInducing.isOpen_iff.1 Φ.open_source
  refine ⟨N₀, g₀, Ω, hΩ, hΩO.ge hxΦ, fun y hy ↦ ⟨(hg₀ y (hΩO.le hy)).1, (hg₀ y (hΩO.le hy)).2,
    fun q hq ↦ ⟨fun h ↦ ?_, ?_⟩⟩⟩
  · rw [hN₀] at h
    obtain ⟨z, -, rfl⟩ := h
    exact mem_range_self _
  · rintro ⟨z, rfl⟩
    exact hOmem z (hΩO.le hq)

/-- A signed model of the image of an embedded manifold near an interior point, with the map into
it preserving orientation. -/
theorem exists_localModel (hdim : finrank ℝ E = d) (o : ManifoldOrientation I X) {F : X → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (hemb : IsEmbedding F)
    (hd : ∀ x, Injective (differential I 𝓘(ℝ, V) F x)) (hx : I.IsInteriorPoint x) :
    ∃ (N : SignedSubmanifold ℤˣ d V) (g : X → N.Space) (Ω : Set V), IsOpen Ω ∧ F x ∈ Ω ∧
      ∀ y, F y ∈ Ω → N.incl ∘ g =ᶠ[𝓝 y] F ∧ ContMDiffAt I (𝓡 d) ∞ g y ∧
        PreservesOrientationAt o N.orientation g y ∧
        ∀ q ∈ Ω, q ∈ N.carrier ↔ q ∈ range F := by
  obtain ⟨N₀, g₀, Ω₀, hΩ₀, hxΩ₀, hg₀⟩ := exists_localImage (1 : ℤˣ) hdim hF hemb hd hx
  -- choose the signs so that the map preserves orientation at the point
  obtain ⟨N, hN, g, hg, hgx⟩ : ∃ N : SignedSubmanifold ℤˣ d V, N.carrier = N₀.carrier ∧
      ∃ g : X → N.Space,
        (∀ y, F y ∈ Ω₀ → N.incl ∘ g =ᶠ[𝓝 y] F ∧ ContMDiffAt I (𝓡 d) ∞ g y) ∧
        PreservesOrientationAt o N.orientation g x := by
    obtain ⟨he, hs, -⟩ := hg₀ x hxΩ₀
    have hb : Bijective (differential I (𝓡 d) g₀ x) := by
      have hinj : Injective (differential I (𝓡 d) g₀ x).toLinearMap := fun u v huv ↦ by
        refine hd x ?_
        have h1 := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, V))
        rw [mfderiv_comp x ((N₀.contMDiff_incl _).mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp))] at h1
        show mfderiv I 𝓘(ℝ, V) F x u = mfderiv I 𝓘(ℝ, V) F x v
        rw [← h1]
        exact congrArg (N₀.tangentMap (g₀ x)) huv
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [hdim])).1 hinj⟩
    rcases preservesOrientationAt_or_neg (o := o) (o' := N₀.orientation) hb with h | h
    · exact ⟨N₀, rfl, g₀, fun y hy ↦ ⟨(hg₀ y hy).1, (hg₀ y hy).2.1⟩, h⟩
    · refine ⟨N₀.negSigns, rfl, N₀.negSignsPoint ∘ g₀, fun y hy ↦ ⟨(hg₀ y hy).1,
        N₀.negSigns.contMDiffAt_of_incl (hF.contMDiffAt.congr_of_eventuallyEq (hg₀ y hy).1)⟩,
        (N₀.preservesOrientationAt_negSignsPoint _).comp h ?_ (hs.mdifferentiableAt (by simp))⟩
      exact (N₀.negSigns.contMDiff_of_incl N₀.contMDiff_incl).mdifferentiableAt (by simp)
  obtain ⟨O, hOsub, hOo, hxO⟩ := mem_nhds_iff.1
    (hgx.eventually ((hg x hxΩ₀).2.of_le (by simp)))
  obtain ⟨Ω, hΩ, hΩO⟩ := hemb.isInducing.isOpen_iff.1 hOo
  exact ⟨N, g, Ω₀ ∩ Ω, hΩ₀.inter hΩ, ⟨hxΩ₀, hΩO.ge hxO⟩, fun y hy ↦ ⟨(hg y hy.1).1,
    (hg y hy.1).2, hOsub (hΩO.le hy.2), fun q hq ↦ hN ▸ (hg₀ y hy.1).2.2 q hq.1⟩⟩

/-- An embedded manifold without boundary is diffeomorphic over its embedding to every signed
submanifold with its image as underlying set. -/
theorem exists_diffeomorph_of_range {ε : Type*} [InvolutiveNeg ε]
    {P : SignedSubmanifold ε d V} (hdim : finrank ℝ E = d) {F : X → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (hemb : IsEmbedding F)
    (hd : ∀ x, Injective (differential I 𝓘(ℝ, V) F x))
    (hint : ∀ x : X, I.IsInteriorPoint x) (hP : P.carrier = range F) :
    ∃ e : X ≃ₘ^∞⟮I, 𝓡 d⟯ P.Space, ∀ x, P.incl (e x) = F x := by
  set e : X → P.Space := fun y ↦ P.point (F y) (hP ▸ mem_range_self y)
  have hes : ∀ y, ContMDiffAt I (𝓡 d) ∞ e y := fun y ↦ P.contMDiffAt_of_incl hF.contMDiffAt
  have hinj : ∀ y, Injective (differential I (𝓡 d) e y).toLinearMap := fun y u v huv ↦ by
    refine hd y ?_
    show mfderiv I 𝓘(ℝ, V) (P.incl ∘ e) y u = mfderiv I 𝓘(ℝ, V) (P.incl ∘ e) y v
    rw [mfderiv_comp y ((P.contMDiff_incl _).mdifferentiableAt (by simp))
      ((hes y).mdifferentiableAt (by simp))]
    exact congrArg (P.tangentMap (e y)) huv
  have hbij : ∀ y, Bijective (differential I (𝓡 d) e y) := fun y ↦
    ⟨hinj y, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hdim])).1 (hinj y)⟩
  have hl : IsLocalDiffeomorph I (𝓡 d) ∞ e := fun y ↦
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint (hint y) univ_mem
      (fun z _ ↦ (hes z).contMDiffWithinAt) (hbij y)
  have heb : Bijective e := by
    refine ⟨fun y y' h ↦ hemb.injective (congrArg P.incl h), fun p ↦ ?_⟩
    obtain ⟨y, hy⟩ := hP.le (P.incl_mem p)
    exact ⟨y, P.incl_injective hy⟩
  exact ⟨Manifold.diffeomorphOfBijectiveLocal e hl heb, fun _ ↦ rfl⟩

/-- The image of an oriented manifold without boundary under a smooth embedding with injective
differentials is a signed submanifold, to whose space the manifold is diffeomorphic by an
orientation preserving map over the embedding. -/
theorem exists_of_isEmbedding (hdim : finrank ℝ E = d) (o : ManifoldOrientation I X) {F : X → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (hemb : IsEmbedding F)
    (hd : ∀ x, Injective (differential I 𝓘(ℝ, V) F x))
    (hint : ∀ x : X, I.IsInteriorPoint x) :
    ∃ P : SignedSubmanifold ℤˣ d V, P.carrier = range F ∧
      ∃ e : X ≃ₘ^∞⟮I, 𝓡 d⟯ P.Space, (∀ x, P.incl (e x) = F x) ∧
        IsOrientationPreserving o P.orientation e := by
  let rel : V → (Fin d → V) → ℤˣ → Prop := fun q w a ↦
    ∃ (y : X) (N : SignedSubmanifold ℤˣ d V) (g : X → N.Space), F y = q ∧
      N.incl ∘ g =ᶠ[𝓝 y] F ∧ ContMDiffAt I (𝓡 d) ∞ g y ∧
      PreservesOrientationAt o N.orientation g y ∧ N.HasSign q w a
  have hrel : ∀ {N : SignedSubmanifold ℤˣ d V} {g : X → N.Space} {y : X} {w : Fin d → V} {a : ℤˣ},
      N.incl ∘ g =ᶠ[𝓝 y] F → ContMDiffAt I (𝓡 d) ∞ g y →
      PreservesOrientationAt o N.orientation g y →
      (rel (F y) w a ↔ N.HasSign (F y) w a) := by
    intro N g y w a he hs hg
    refine ⟨?_, fun h ↦ ⟨y, N, g, rfl, he, hs, hg, h⟩⟩
    rintro ⟨y', N', g', hy', he', hs', hg', h⟩
    obtain rfl := hemb.injective hy'
    rw [← show N'.incl (g' y') = F y' from he'.self_of_nhds] at h ⊢
    exact (hasSign_iff_of_preservesOrientationAt (he'.trans he.symm)
      (hs'.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) hg' hg w a).1 h
  set P := ofLocal (range F) rel (fun ⟨y, _, _, hy, _⟩ ↦ hy ▸ mem_range_self y) fun q hq ↦ by
    obtain ⟨x, rfl⟩ := hq
    obtain ⟨N, g, Ω, hΩ, hxΩ, h⟩ := exists_localModel hdim o hF hemb hd (hint x)
    refine ⟨N, mem_of_superset (hΩ.mem_nhds hxΩ) fun q hq ↦
      ⟨((h x hxΩ).2.2.2 q hq).symm, fun w a ↦ ?_⟩⟩
    by_cases hqF : q ∈ range F
    · obtain ⟨y, rfl⟩ := hqF
      exact hrel (h y hq).1 (h y hq).2.1 (h y hq).2.2.1
    · refine ⟨fun ⟨y, _, _, hy, _⟩ ↦ absurd ⟨y, hy⟩ hqF, fun h' ↦ absurd ?_ hqF⟩
      exact ((h x hxΩ).2.2.2 q hq).1 (N.isTangentFrame h').1
  have hP : P.carrier = range F := rfl
  obtain ⟨e, he'⟩ := exists_diffeomorph_of_range hdim hF hemb hd hint hP
  refine ⟨P, hP, e, he', fun y ↦ ?_⟩
  obtain ⟨N, g, Ω, -, hyΩ, h⟩ := exists_localModel hdim o hF hemb hd (hint y)
  obtain ⟨he, hs, hg, -⟩ := h y hyΩ
  refine preservesOrientationAt_of_hasSign hdim (g' := e)
    (he.trans (.of_forall fun z ↦ (he' z).symm)) (hs.mdifferentiableAt (by simp))
    (e.mdifferentiable (by simp) y) hg fun w a hw ↦ ?_
  rw [show N.incl (g y) = F y from he.self_of_nhds] at hw ⊢
  exact (hrel he hs hg).2 hw

/-- The image of a manifold without boundary under a smooth embedding with injective
differentials is a signed submanifold for a single sign, diffeomorphic to the manifold over the
embedding. -/
theorem exists_of_isEmbedding_of_unique {ε : Type*} [InvolutiveNeg ε] [Unique ε]
    (hdim : finrank ℝ E = d) {F : X → V} (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (hemb : IsEmbedding F)
    (hd : ∀ x, Injective (differential I 𝓘(ℝ, V) F x)) (hint : ∀ x : X, I.IsInteriorPoint x) :
    ∃ P : SignedSubmanifold ε d V, P.carrier = range F ∧
      ∃ e : X ≃ₘ^∞⟮I, 𝓡 d⟯ P.Space, ∀ x, P.incl (e x) = F x := by
  have hS : IsSubmanifold d (range F) := IsSubmanifold.of_local fun q hq ↦ by
    obtain ⟨x, rfl⟩ := hq
    obtain ⟨N, g, Ω, hΩ, hxΩ, h⟩ := exists_localImage (default : ε) hdim hF hemb hd (hint x)
    exact ⟨N.carrier, N.isSubmanifold, mem_of_superset (hΩ.mem_nhds hxΩ)
      fun q hq ↦ ((h x hxΩ).2.2 q hq).symm⟩
  exact ⟨ofUnique hS, rfl, exists_diffeomorph_of_range hdim hF hemb hd hint rfl⟩

end Canon.SignedSubmanifold

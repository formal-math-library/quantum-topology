/-
Framed curves in collars and the diffeomorphisms which carry them.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.SideIsotopy
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Pair.PairInvariance
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PairValue
import Canon.Trisection.Proofs.Standard.Sides

/-!
# Framed curves in a collar

A closed curve on the frontier of a side is framed by the line of the collar.  An isotopy of the
frontier extends to a diffeomorphism of the manifold which is a product with the line on a band
of the collar, so it carries these framed curves to each other, and the values of manifolds with
such curves follow.

## Main definitions and results

* `HandleCalculus.Standard.surfaceBand`: a curve with the framing of the collar.
* `HandleCalculus.Standard.tangentMap_surfaceBand`: diffeomorphisms carry these.
* `HandleCalculus.Standard.exists_bandExtension`: the extension of an isotopy.
* `HandleCalculus.HasPairValue.map`: values follow diffeomorphisms.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Canon

namespace Standard

variable {F X : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- The curve `γ` at height zero in the collar `C`, framed by the line of the collar. -/
def surfaceBand (C : F × ℝ → X) (γ : ℝ → F) (t : ℝ) : TangentBundle (𝓡 3) X :=
  tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C ⟨(γ t, 0), (0, 1)⟩

/-- Collars with the same band about the curve give it the same framing. -/
theorem surfaceBand_congr {C C' : F × ℝ → X} {γ : ℝ → F}
    (h : ∀ u, ∀ᶠ z in 𝓝 (γ u, (0 : ℝ)), C z = C' z) : surfaceBand C γ = surfaceBand C' γ := by
  funext t
  have he : C =ᶠ[𝓝 (γ t, (0 : ℝ))] C' := h _
  refine Bundle.TotalSpace.ext he.eq_of_nhds (heq_of_eq ?_)
  show mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C _ _ = mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C' _ _
  rw [he.mfderiv_eq]
  rfl

/-- The framed curves of a collar precomposed with a map of the surface are those of the moved
curves. -/
theorem surfaceBand_comp {F' : Type*} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] {C : F × ℝ → X} {φ : F' → F} {γ : ℝ → F'}
    (hC : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C)
    (hφ : ∀ u, MDifferentiableAt (𝓡 2) (𝓡 2) φ (γ u)) :
    surfaceBand (fun z => C (φ z.1, z.2)) γ = surfaceBand C (φ ∘ γ) := by
  funext t
  set p := γ t
  have hP : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map φ id) (p, (0 : ℝ)) :=
    (MDifferentiableAt.comp (I' := 𝓡 2) (p, (0 : ℝ)) (hφ _) mdifferentiableAt_fst).prodMk
      mdifferentiableAt_snd
  show tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (C ∘ Prod.map φ id) _ = _
  rw [tangentMap_comp_at _ (hC _) hP]
  refine congrArg (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C)
    (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map φ id) (p, (0 : ℝ)) (0, 1) = (0, 1)
  have hφp : MDifferentiableAt (𝓡 2) (𝓡 2) φ p := hφ _
  have hd := (hφp.hasMFDerivAt.comp (p, (0 : ℝ)) (hasMFDerivAt_fst (p, (0 : ℝ)))).prodMk
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (p, (0 : ℝ)))
  refine (DFunLike.congr_fun hd.mfderiv ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)).trans
    (Prod.ext ?_ rfl)
  exact ContinuousLinearMap.map_zero (mfderiv (𝓡 2) (𝓡 2) φ p)

/-- A map which is a product with the line about a curve carries its framed curve. -/
theorem tangentMap_surfaceBand {F' X' : Type*} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [TopologicalSpace X']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X'] {C : F × ℝ → X} {C' : F' × ℝ → X'} {D : X → X'}
    {φ : F → F'} {γ : ℝ → F} (hC : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C)
    (hC' : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C') (hD : MDifferentiable (𝓡 3) (𝓡 3) D)
    (hφ : ∀ u, MDifferentiableAt (𝓡 2) (𝓡 2) φ (γ u))
    (h : ∀ u, ∀ᶠ z in 𝓝 (γ u, (0 : ℝ)), D (C z) = C' (φ z.1, z.2)) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) D (surfaceBand C γ t) = surfaceBand C' (φ ∘ γ) t := by
  rw [← surfaceBand_comp hC' hφ, ← surfaceBand_congr (C := D ∘ C) h]
  exact (tangentMap_comp_at _ (hD _) (hC _)).symm

/-- The framed curves of the thickened surface on the side `1` are the curves of the colour
`2`. -/
theorem surfaceBand_levelCollar {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
    {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier}
    (hc : MDifferentiable ((𝓡 2).prod (𝓡 1)) (𝓡 3) c) (i : Fin T.genus) :
    surfaceBand (levelCollar c 1) (fun t => T.curve 2 i (Circle.exp (2 * π * t))) =
      kappaBand c i := by
  funext t
  set p := T.curve 2 i (Circle.exp (2 * π * t))
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (heightLine 1).toContinuousLinearMap
  have hP : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1))
      (fun z : T.surface.carrier × ℝ => (z.1, L z.2)) (p, (0 : ℝ)) :=
    mdifferentiableAt_fst.prodMk
      ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp) |>.comp (p, (0 : ℝ))
        mdifferentiableAt_snd)
  show tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
    (c ∘ fun z : T.surface.carrier × ℝ => (z.1, L z.2)) _ = _
  rw [tangentMap_comp_at _ (hc _) hP]
  have hL : L 1 = EuclideanSpace.single 0 1 := by
    ext j
    fin_cases j
    simp [L, heightLine_apply, sideSign]
  refine congrArg (tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) c)
    (Bundle.TotalSpace.ext (Prod.ext rfl (map_zero L)) (heq_of_eq ?_))
  have hd := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) (p, (0 : ℝ))).prodMk
    (L.hasMFDerivAt.comp (p, (0 : ℝ)) (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (p, (0 : ℝ))))
  exact (DFunLike.congr_fun hd.mfderiv ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)).trans
    (Prod.ext rfl hL)

variable [T2Space X]

/-- An isotopy of the frontier of a side extends to a diffeomorphism, isotopic to the identity,
which keeps the side and is a product with the line on a band of the collar. -/
theorem exists_bandExtension {F : Type} [TopologicalSpace F] [CompactSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {C : F × ℝ → X} {U : Set X}
    (hC : IsSideCollar C U) {h : F → F} (hh : IsCompactlyIsotopicToId (𝓡 2) h) :
    ∃ D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X, IsCompactlyIsotopicToId (𝓡 3) D ∧ D '' U = U ∧
      (∀ x ∉ range C, D x = x) ∧ ∀ p t, |t| ≤ 1 → D (C (p, t)) = C (h p, t) := by
  obtain ⟨Φ, hΦ, hΦ', h0, h1, -⟩ := hh
  let ρ : ℝ → ℝ := fun t => Real.smoothTransition (2 - t ^ 2)
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hρ0 : ∀ t : ℝ, t ∉ Icc (-2 : ℝ) 2 → ρ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht <;> nlinarith)
  have hi := hC.injective
  have hl := hC.isLocalDiffeomorph
  -- the two families in the product, and their lifts
  let A : Bool → ℝ → F → F := fun b s => cond b (Φ s) (Φ s).symm
  have hA : ∀ b, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => A b p.1 p.2 := fun b => by
    cases b
    exacts [hΦ', hΦ]
  have hA0 : ∀ b p, A b 0 p = p := fun b p => by
    cases b
    · exact (Φ 0).injective (((Φ 0).apply_symm_apply p).trans (h0 p).symm)
    · exact h0 p
  have hAA : ∀ b s p, A b s (A (!b) s p) = p := fun b s p => by
    cases b
    exacts [(Φ s).symm_apply_apply p, (Φ s).apply_symm_apply p]
  let G : Bool → ℝ → F × ℝ → F × ℝ := fun b s q => (A b (s * ρ q.2) q.1, q.2)
  let L : Bool → ℝ → X → X := fun b s => extend C (C ∘ G b s) id
  have hLC : ∀ b s q, L b s (C q) = C (G b s q) := fun b s q => hi.extend_apply _ _ _
  have hLout : ∀ b s x, x ∉ range C → L b s x = x := fun b s x hx => extend_apply' _ _ _ hx
  set Kc : Set X := C '' (univ ×ˢ Icc (-2 : ℝ) 2)
  have hKc : IsCompact Kc := (isCompact_univ.prod isCompact_Icc).image hl.contMDiff.continuous
  have hLK : ∀ b s, ∀ x ∉ Kc, L b s x = x := fun b s x hx => by
    by_cases hr : x ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := hr
      rw [hLC]
      have ht : ρ t = 0 := hρ0 t fun ht => hx ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩
      exact congrArg C (Prod.ext (by
        show A b (s * ρ t) p = p
        rw [ht, mul_zero, hA0]) rfl)
    · exact hLout b s x hr
  have hLs : ∀ b, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × X => L b z.1 z.2 := by
    rintro b ⟨s, x⟩
    by_cases hx : x ∈ range C
    · obtain ⟨q, rfl⟩ := hx
      have : Nonempty (F × ℝ) := ⟨q⟩
      have hinv : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) ((𝓡 2).prod 𝓘(ℝ)) ∞
          (fun z : ℝ × X => invFun C z.2) (s, C q) :=
        ((hl.toPartialDiffeomorphOfInjective hi).contMDiffOn_invFun.contMDiffAt
          (hl.isOpen_range.mem_nhds (mem_range_self q))).comp (s, C q) contMDiffAt_snd
      have hh1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
          (fun z : ℝ × X => z.1 * ρ (invFun C z.2).2) (s, C q) :=
        contMDiffAt_fst.mul ((hρ.contMDiff.comp contMDiff_snd).contMDiffAt.comp _ hinv)
      refine ((hl.contMDiff.contMDiffAt).comp _ (((hA b).contMDiffAt.comp _ (hh1.prodMk
        (contMDiffAt_fst.comp _ hinv))).prodMk
          (contMDiffAt_snd.comp _ hinv))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (s, C q)).eventually
        (hl.isOpen_range.mem_nhds (mem_range_self q))] with z hz
      obtain ⟨w, hw⟩ := hz
      show L b z.1 z.2 = C (A b (z.1 * ρ (invFun C z.2).2) (invFun C z.2).1, (invFun C z.2).2)
      rw [← hw, hLC, leftInverse_invFun hi w]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (s, x)).eventually
        (hKc.isClosed.isOpen_compl.mem_nhds fun h => hx (image_subset_range C _ h))] with z hz
      exact hLK b z.1 z.2 hz
  have hLL : ∀ b s x, L b s (L (!b) s x) = x := fun b s x => by
    by_cases hr : x ∈ range C
    · obtain ⟨q, rfl⟩ := hr
      rw [hLC, hLC]
      exact congrArg C (Prod.ext (hAA b (s * ρ q.2) q.1) rfl)
    · rw [hLout _ s x hr, hLout b s x hr]
  have hone : ∀ b s, ContMDiff (𝓡 3) (𝓡 3) ∞ (L b s) := fun b s =>
    (hLs b).comp (contMDiff_const.prodMk contMDiff_id)
  let D : ℝ → (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) := fun s =>
    { toFun := L true s
      invFun := L false s
      left_inv := hLL false s
      right_inv := hLL true s
      contMDiff_toFun := hone true s
      contMDiff_invFun := hone false s }
  have hD0 : ∀ x, D 0 x = x := fun x => by
    show L true 0 x = x
    by_cases hr : x ∈ range C
    · obtain ⟨q, rfl⟩ := hr
      rw [hLC]
      exact congrArg C (Prod.ext (by
        show A true (0 * ρ q.2) q.1 = q.1
        rw [zero_mul, hA0]) rfl)
    · exact hLout _ _ x hr
  have hmem : ∀ b x, L b 1 x ∈ U ↔ x ∈ U := fun b x => by
    by_cases hr : x ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := hr
      rw [hLC]
      exact (hC.mem_iff _ _).trans (hC.mem_iff p t).symm
    · rw [hLout b 1 x hr]
  refine ⟨D 1, ⟨D, hLs true, hLs false, hD0, rfl, Kc, hKc, fun s x hx => hLK true s x hx⟩,
    Subset.antisymm ?_ fun y hy => ⟨L false 1 y, (hmem false y).2 hy, hLL true 1 y⟩,
    fun x hx => hLout true 1 x hx, fun p t ht => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hmem true x).2 hx
  show L true 1 (C (p, t)) = _
  rw [hLC]
  refine congrArg C (Prod.ext ?_ rfl)
  show Φ (1 * ρ t) p = h p
  rw [one_mul, show ρ t = 1 from Real.smoothTransition.one_of_one_le (by
    nlinarith [abs_le.1 ht]), h1]

end Standard

section Values

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- The value of a manifold with loops is that of its image under an orientation preserving
diffeomorphism, with the images of the loops. -/
theorem HasPairValue.map {Y Y' : ClosedOrientedManifold 3} {m : ℕ}
    {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {T' : Fin m → ℝ → TangentBundle (𝓡 3) Y'.carrier} {W : Fin m → SimpleClass C → k} {z : k}
    (h : HasPairValue Y T W z) (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hφ : (Manifold.Orientation.ofOther Y.orientation).Preserves
      (Manifold.Orientation.ofOther Y'.orientation) φ)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 3) φ (T i t) = T' i t) : HasPairValue Y' T' W z := by
  have key : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      (f : N → Y.carrier) (v : TangentBundle (𝓡 3) N),
      tangentMap (𝓡 3) (𝓡 3) (φ ∘ f) v =
        tangentMap (𝓡 3) (𝓡 3) φ (tangentMap (𝓡 3) (𝓡 3) f v) := by
    intro N _ _ f v
    have hd : MDifferentiable (𝓡 3) (𝓡 3) φ := φ.contMDiff.mdifferentiable (by simp)
    have hs : MDifferentiable (𝓡 3) (𝓡 3) φ.symm := φ.symm.contMDiff.mdifferentiable (by simp)
    by_cases hf : MDifferentiableAt (𝓡 3) (𝓡 3) f v.proj
    · exact tangentMap_comp_at v (hd _) hf
    · have hg : ¬ MDifferentiableAt (𝓡 3) (𝓡 3) (φ ∘ f) v.proj := fun h' =>
        hf (((hs _).comp v.proj h').congr_of_eventuallyEq
          (Eventually.of_forall fun x => (φ.symm_apply_apply (f x)).symm))
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) (φ ∘ f) v.proj v.snd =
        mfderiv (𝓡 3) (𝓡 3) φ (f v.proj) (mfderiv (𝓡 3) (𝓡 3) f v.proj v.snd)
      rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt hf]
      exact (ContinuousLinearMap.map_zero (mfderiv (𝓡 3) (𝓡 3) φ (f v.proj))).symm
  -- linear equivalences carry positive frames to positive frames
  have pos : ∀ (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))))
      (v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)),
      IsPositiveFrame o v →
        IsPositiveFrame (_root_.Orientation.map _ A o) (fun i => A (v i)) := by
    intro A o v h
    obtain ⟨η, hη, h2, hp⟩ := h
    subst h2
    refine ⟨η.compLinearMap A.symm.toLinearMap, fun h0 => hη ?_, rfl, by simpa using hp⟩
    ext u
    simpa using DFunLike.congr_fun h0 (fun i => A (u i))
  have frame : ∀ (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (o o' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))))
      (v w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)),
      _root_.Orientation.map _ A o = o' → (∀ i, A (v i) = w i) →
        (IsPositiveFrame o v ↔ IsPositiveFrame o' w) := by
    intro A o o' v w ho hw
    obtain rfl : (fun i => A (v i)) = w := funext hw
    subst ho
    refine ⟨pos A o v, fun h => ?_⟩
    have h' := pos A.symm _ _ h
    have hs : _root_.Orientation.map _ A.symm (_root_.Orientation.map _ A o) = o :=
      (_root_.Orientation.map _ A).symm_apply_apply o
    rw [hs] at h'
    simpa only [LinearEquiv.symm_apply_apply] using h'
  have hr : ∀ o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (Equiv.refl _) o = o :=
    fun o => by simp
  obtain ⟨F, K, e, ⟨hK, τ, ψ, σ, hτ, g, hψ⟩, rfl⟩ := h
  refine ⟨F, K, e, ⟨hK, τ, _, _, hτ, g.comp_diffeomorph φ fun x => ?_, fun i t =>
    (key _ _).trans ((congrArg _ (hψ i t)).trans (hT i t))⟩, rfl⟩
  obtain ⟨A, hA, ho⟩ := hφ x
  refine ⟨rfl, fun v => ?_⟩
  exact frame A _ _ v _ ((hr _).symm.trans ho) fun i => hA (v i)

end Values

end HandleCalculus

end

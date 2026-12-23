import Canon.Other.Proofs.Lemmas.Manifold.FramedLinkAlong
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.AlongComp
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Image
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryTarget
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ReadValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LinkImage
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedTransfer
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CoreLink
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurgeryTrade.Components
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Transport
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.CompositeSurgery
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.WeightShift
import Canon.Other.Proofs.TQFT.NonSemisimple.StateSpace

/-!
# The surgery trade for adapted collars

When the collar of a state and that of the filling it is surgery on meet the graphs in straight
lines, the composites with a test are closed manifolds related by surgery on the core, so their
values differ by the factor of the closed case, and the weights make that factor free of the test.

## Main results

* `Canon.DecoratedCobordism.exists_vector_eq_of_adapted`
-/

noncomputable section

open CategoryTheory Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open EmbeddedRibbonGraph IsCollarGluing UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}
  {W : DecoratedCobordism (DecoratedSurface.empty r) S}
  {N : DecoratedCobordism S (DecoratedSurface.empty r)}
  {x : Bordism (DecoratedSurface.empty r).surface S.surface}
  {σ : Fin 1 → Circle × ℂ → x.carrier} {τ : Fin 1 → Circle × ℂ → W.Carrier}
  {ψ : x.carrier → W.Carrier}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) x.carrier}

/-- The core of the one tube of a link with straight band is its set of points. -/
private theorem image_eq_core {X Y : ClosedOrientedManifold 2} {B : Bordism X Y}
    {θ : Fin 1 → Circle × ℂ → B.carrier} {K : FramedLink (collarModel 2) B.carrier}
    (hK : K.numComponents = 1) (hKb : ∀ i t, K.band i t = B.straightCore (θ 0) t) :
    K.image = ⋃ i, coreCircle (θ i) := by
  ext p
  rw [FramedLink.mem_image, mem_iUnion]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨0, Circle.exp (2 * Real.pi * t),
      (congrArg Bundle.TotalSpace.proj (hKb i t)).symm⟩
  · rintro ⟨i, z, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨t, ht⟩ := Circle.exp_surjective z
    refine ⟨⟨0, by omega⟩, t / (2 * Real.pi),
      (congrArg Bundle.TotalSpace.proj (hKb _ _)).trans (congrArg (θ 0) (Prod.ext ?_ rfl))⟩
    show Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = z
    rw [mul_div_cancel₀ _ (by positivity), ht]

private theorem notMem_core_of_disjoint (hG : Disjoint G.image (range (σ 0))) {u : x.carrier}
    (hu : u ∈ G.image) : u ∈ (⋃ i, coreCircle (σ i))ᶜ := fun hm => by
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
  exact disjoint_left.1 hG hu ⟨(z, 0), by rw [← hz, Subsingleton.elim i 0]⟩

/-- The closed composite of the state with a test is surgery on the tube in the composite of the
filling with the test, whose graph is made of that of the filling and that of the test. -/
private theorem exists_gluingData (h : x.IsSurgeryAlong W.bordism σ τ ψ)
    (hG : Disjoint G.image (range (σ 0))) (hGW : IsCarriedBy ψ G W.graph)
    (hGs : G.strandsAlong (collarModel 2) ψ univ = W.graph.strandsAlong (collarModel 2) id univ)
    (hGcp : G.couponsAlong ψ = W.graph.couponsAlong id)
    {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {Φ : (W.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
    (hC : W.IsCollarGluing N C Φ) :
    ∃ (ρ : Fin 1 → Circle × ℂ → C.Carrier) (Ψ : (x.comp N.bordism).carrier → C.Carrier),
      (x.comp N.bordism).IsSurgeryAlong C.bordism (x.compTubes N.bordism σ) ρ Ψ ∧
      (∀ u ∈ (⋃ i, coreCircle (σ i))ᶜ,
        Ψ ((x.gluing N.bordism).inl u) = Φ ((W.bordism.gluing N.bordism).inl (ψ u))) ∧
      (∀ v, Ψ ((x.gluing N.bordism).inr v) = Φ ((W.bordism.gluing N.bordism).inr v)) ∧
      ∃ GB : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
          (collarModel 2) (x.comp N.bordism).carrier,
        GB.numEnds = 0 ∧ Disjoint GB.image (range (x.compTubes N.bordism σ 0)) ∧
        IsCarriedBy Ψ GB C.graph ∧
        GB.strandsAlong (collarModel 2) id univ =
          G.strandsAlong (collarModel 2) (x.gluing N.bordism).inl univ ∪
            N.graph.strandsAlong (collarModel 2) (x.gluing N.bordism).inr univ ∧
        GB.couponsAlong id = G.couponsAlong (x.gluing N.bordism).inl ∪
          N.graph.couponsAlong (x.gluing N.bordism).inr := by
  set Γ := x.gluing N.bordism
  set Γ' := W.bordism.gluing N.bordism
  obtain ⟨ψ', hψ', hl, hr'⟩ := h.exists_comp N.bordism
  have hsur := hψ'.map_target Φ hC.isOrientationPreserving
    (fun _ => Eventually.of_forall fun p => (hC.inCollar p).symm)
    (fun _ => Eventually.of_forall fun p => (hC.outCollar p).symm)
  refine ⟨_, Φ ∘ ψ', hsur, fun u hu => congrArg Φ (hl u hu), fun v => congrArg Φ (hr' v), ?_⟩
  obtain ⟨φ₂, hs, hleft⟩ := hsur.symm
  set θ := x.compTubes N.bordism σ
  have hinlO : ∀ u ∈ (⋃ i, coreCircle (σ i))ᶜ, Γ.inl u ∈ (⋃ i, coreCircle (θ i))ᶜ :=
    fun u hu hm => by
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
      exact hu (mem_iUnion.2 ⟨i, z, Γ.inl_injective hz⟩)
  have hinrO : ∀ v, Γ.inr v ∈ (⋃ i, coreCircle (θ i))ᶜ := fun v hm => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    exact Γ.inl_ne_inr (x.tube_mem_away₁ h.range_subset N.bordism i (z, 0)) hz
  set D : Set C.Carrier := (⋃ i, coreCircle
    ((Φ ∘ W.bordism.compTubes N.bordism τ i) ∘ discConj))ᶜ
  have hD : ∀ p ∈ (⋃ i, coreCircle (θ i))ᶜ, Φ (ψ' p) ∈ D := fun p hp hm => by
    refine hsur.gluing.image_compl.subset ⟨p, hp, rfl⟩ ?_
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    refine mem_iUnion.2 ⟨i, z, Eq.trans (congrArg (Φ ∘ W.bordism.compTubes N.bordism τ i) ?_) hz⟩
    exact Prod.ext rfl (map_zero Complex.conjCLE).symm
  have hWi : ∀ w ∈ W.graph.image, ∃ u ∈ G.image, u ∈ (⋃ i, coreCircle (σ i))ᶜ ∧
      Φ (Γ'.inl w) = Φ (ψ' (Γ.inl u)) := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := hGW.image_eq.ge hw
    exact ⟨u, hu, notMem_core_of_disjoint hG hu,
      (congrArg Φ (hl u (notMem_core_of_disjoint hG hu))).symm⟩
  have hCD : C.graph.image ⊆ D := by
    rw [hC.image]
    rintro _ (⟨w, hw, rfl⟩ | ⟨v, -, rfl⟩)
    · obtain ⟨u, -, huO, he⟩ := hWi w hw
      exact (show (Φ ∘ Γ'.inl) w = _ from he) ▸ hD _ (hinlO u huO)
    · exact (show Φ (ψ' (Γ.inr v)) = (Φ ∘ Γ'.inr) v from congrArg Φ (hr' v)) ▸ hD _ (hinrO v)
  have hDo : IsOpen D := hs.isClosed_cores.isOpen_compl
  obtain ⟨GB, hn, hGi, hGc, hGcp', hGs'⟩ := exists_image_of_injOn hDo hs.gluing.injOn
    hs.gluing.contMDiffOn (fun y hy => (bijective_differential (hs.isLocalDiffeomorphAt hy)
      (by simp)).1) C.graph hCD
  have hGB : ∀ q ∈ GB.image, (∃ u ∈ G.image, q = Γ.inl u ∧ u ∈ (⋃ i, coreCircle (σ i))ᶜ) ∨
      ∃ v, q = Γ.inr v := by
    rw [hGi, hC.image]
    rintro _ ⟨_, ⟨w, hw, rfl⟩ | ⟨v, -, rfl⟩, rfl⟩
    · obtain ⟨u, hu, huO, he⟩ := hWi w hw
      exact .inl ⟨u, hu, (congrArg φ₂ he).trans (hleft _ (hinlO u huO)), huO⟩
    · exact .inr ⟨v, (congrArg (φ₂ ∘ Φ) (hr' v).symm).trans (hleft _ (hinrO v))⟩
  have hGBO : GB.image ⊆ (⋃ i, coreCircle (θ i))ᶜ := fun q hq => by
    obtain ⟨u, -, rfl, hu⟩ | ⟨v, rfl⟩ := hGB q hq
    exacts [hinlO u hu, hinrO v]
  refine ⟨GB, hn.trans C.numEnds_eq_zero, ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.2 fun q hq ⟨p, hp⟩ => ?_
    obtain ⟨u, hu, rfl, -⟩ | ⟨v, rfl⟩ := hGB q hq
    · exact disjoint_left.1 hG hu ⟨p, Γ.inl_injective hp⟩
    · exact Γ.inl_ne_inr (x.tube_mem_away₁ h.range_subset N.bordism 0 p) hp
  · refine hGc.symm_of_leftInverse hsur.isClosed_cores.isOpen_compl hGBO hsur.gluing.contMDiffOn
      (fun q hq => (bijective_differential (hsur.isLocalDiffeomorphAt (hGBO hq)) (by simp)).1)
      fun y hy => ⟨(hs.isLocalDiffeomorphAt (hCD hy)).mdifferentiableAt (by simp),
        eventually_of_mem (hDo.mem_nhds (hCD hy)) fun z hz => ?_⟩
    obtain ⟨p, hp, rfl⟩ : z ∈ (Φ ∘ ψ') '' (⋃ i, coreCircle (θ i))ᶜ := by
      rw [hsur.gluing.image_compl]
      intro hm
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      exact hz (mem_iUnion.2 ⟨i, c, (congrArg (Φ ∘ W.bordism.compTubes N.bordism τ i)
        (Prod.ext rfl (map_zero Complex.conjCLE) : discConj (c, (0 : ℂ)) = (c, 0))).trans hc⟩)
    exact congrArg (Φ ∘ ψ') (hleft p hp)
  · have hmd : ∀ y ∈ C.graph.image, MDifferentiableAt (collarModel 2) (collarModel 2) φ₂ y :=
      fun y hy => (hs.isLocalDiffeomorphAt (hCD hy)).mdifferentiableAt (by simp)
    rw [hGs']
    refine (strandsAlong_comp_eq_image (T := C.graph) (h := id) (g := φ₂)
      fun e t ht _ => ⟨mdifferentiableAt_id, hmd _ (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))⟩).trans ?_
    rw [hC.strands, Set.image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · have hW : ∀ y ∈ W.graph.image,
          MDifferentiableAt (collarModel 2) (collarModel 2) φ₂ (Φ (Γ'.inl y)) :=
        fun y hy => hmd _ (by rw [hC.image]; exact .inl ⟨y, hy, rfl⟩)
      refine (strandsAlong_comp_eq_image (T := W.graph) (h := Φ ∘ Γ'.inl) (g := φ₂)
        fun e t ht _ => ⟨(contMDiff_left (M₂ := N) Φ).mdifferentiable (by simp) _,
          hW _ (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))⟩).symm.trans ?_
      have hWd : ∀ y ∈ W.graph.image,
          MDifferentiableAt (collarModel 2) (collarModel 2) (φ₂ ∘ (Φ ∘ Γ'.inl)) y := fun y hy =>
        (hW y hy).comp y ((contMDiff_left (M₂ := N) Φ).mdifferentiable (by simp) y)
      refine (strandsAlong_comp_eq_image (T := W.graph) (h := id) (g := φ₂ ∘ (Φ ∘ Γ'.inl))
        fun e t ht _ => ⟨mdifferentiableAt_id,
          hWd _ (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))⟩).trans ?_
      rw [← hGs]
      refine (strandsAlong_comp_eq_image (T := G) (h := ψ) (g := φ₂ ∘ (Φ ∘ Γ'.inl))
        fun e t ht _ => ?_).symm.trans (strandsAlong_congr G (fun p hp => ?_) univ)
      · have hp : G.curve e t ∈ G.image := .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
        exact ⟨(h.isLocalDiffeomorphAt (notMem_core_of_disjoint hG hp)).mdifferentiableAt
          (by simp), hWd _ (hGW.image_eq.subset ⟨_, hp, rfl⟩)⟩
      · filter_upwards [h.isClosed_cores.isOpen_compl.mem_nhds (notMem_core_of_disjoint hG hp)]
          with u hu
        exact (congrArg (φ₂ ∘ Φ) (hl u hu).symm).trans (hleft _ (hinlO u hu))
    · refine (strandsAlong_comp_eq_image (T := N.graph) (h := Φ ∘ Γ'.inr) (g := φ₂)
        fun e t ht _ => ⟨(contMDiff_right (M₁ := W) Φ).mdifferentiable (by simp) _,
          hmd _ (by rw [hC.image]; exact .inr ⟨_, .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩), rfl⟩)⟩
        ).symm.trans ?_
      exact congrArg (fun f => N.graph.strandsAlong (collarModel 2) f univ) (funext fun v =>
        (congrArg (φ₂ ∘ Φ) (hr' v).symm).trans (hleft _ (hinrO v)))
  · rw [hGcp']
    refine (C.graph.couponsAlong_comp id φ₂).trans ?_
    rw [hC.coupons, Set.image_union, ← couponsAlong_comp, ← couponsAlong_comp]
    refine congrArg₂ (· ∪ ·) ?_ (congrArg N.graph.couponsAlong (funext fun v =>
      (congrArg (φ₂ ∘ Φ) (hr' v).symm).trans (hleft _ (hinrO v))))
    refine (W.graph.couponsAlong_comp id (φ₂ ∘ Φ ∘ Γ'.inl)).trans ?_
    rw [← hGcp, ← couponsAlong_comp]
    refine congrArg range (funext fun c => Prod.ext rfl (funext fun p => ?_))
    have hu := notMem_core_of_disjoint hG (G.coupon_mem_image c p.2)
    exact (congrArg (φ₂ ∘ Φ) (hl _ hu).symm).trans (hleft _ (hinlO _ hu))

variable {K : FramedLink (collarModel 2) x.carrier} {U : UnrolledWeightModule r}

/-- A core filling, moved onto the filling, composes with the test to the composite of the filling
with the test, the new core coloured, and its class is read along the gluing map. -/
private theorem exists_coreComposite (h : x.IsSurgeryAlong W.bordism σ τ ψ)
    (hGW : IsCarriedBy ψ G W.graph)
    (hx : x.HasAdaptedEnds G S.endPoints) (hx0 : Disjoint (range x.outCollar) (coreCircle (σ 0)))
    (hN : N.HasAdaptedInCollar) (hK : K.numComponents = 1)
    (hKb : ∀ i t, K.band i t = x.straightCore (σ 0) t)
    {V : DecoratedCobordism (DecoratedSurface.empty r) S}
    {φ : V.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ x.carrier}
    (hV : IsCoreFilling W ψ G K (fun _ => U) V φ)
    {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {Φ : (W.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
    (hC : W.IsCollarGluing N C Φ)
    {ρ : Fin 1 → Circle × ℂ → C.Carrier} {Ψ : (x.comp N.bordism).carrier → C.Carrier}
    (hsur : (x.comp N.bordism).IsSurgeryAlong C.bordism (x.compTubes N.bordism σ) ρ Ψ)
    (hΨl : ∀ u ∈ (⋃ i, coreCircle (σ i))ᶜ,
      Ψ ((x.gluing N.bordism).inl u) = Φ ((W.bordism.gluing N.bordism).inl (ψ u)))
    (hΨr : ∀ v, Ψ ((x.gluing N.bordism).inr v) = Φ ((W.bordism.gluing N.bordism).inr v))
    {GB : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) (x.comp N.bordism).carrier}
    (hGd : Disjoint GB.image (range (x.compTubes N.bordism σ 0)))
    (hGBC : IsCarriedBy Ψ GB C.graph)
    (hGs : GB.strandsAlong (collarModel 2) id univ =
      G.strandsAlong (collarModel 2) (x.gluing N.bordism).inl univ ∪
        N.graph.strandsAlong (collarModel 2) (x.gluing N.bordism).inr univ)
    (hGcp : GB.couponsAlong id = G.couponsAlong (x.gluing N.bordism).inl ∪
      N.graph.couponsAlong (x.gluing N.bordism).inr)
    {KB : FramedLink (collarModel 2) (x.comp N.bordism).carrier} (hKB : KB.numComponents = 1)
    (hKBb : ∀ i t, KB.band i t =
      (x.comp N.bordism).straightCore (x.compTubes N.bordism σ 0) t) :
    ∃ CU : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      IsComposite V N CU ∧
      CU.weight = V.weight + N.weight - maslovIndex S.surface.cupForm
        (x.pushLagrangian (DecoratedSurface.empty r).lagrangian) S.lagrangian
        (N.bordism.pullLagrangian (DecoratedSurface.empty r).lagrangian) ∧
      ∃ φU : CU.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (x.comp N.bordism).carrier,
        IsOrientationPreserving CU.bordism.orientation (x.comp N.bordism).orientation φU ∧
        (∃ h, IsCarriedBy φU CU.graph ((KB.toRibbonGraph
          (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1.union GB h)) ∧
        ∃ J : C(CU.Complement, C.Complement), (∀ p, (J p : C.Carrier) = Ψ (φU p.1)) ∧
          ∀ c, RelativeCohomologyOne.toHomologyHom C.omega (singularHomologyMap 1 J c) =
            RelativeCohomologyOne.toHomologyHom CU.omega c := by
  have hemp : IsEmpty (DecoratedSurface.empty r).toExtendedSurface.surface.carrier :=
    inferInstanceAs (IsEmpty Empty)
  obtain ⟨hd, hcar⟩ := hV.carried
  have hin : ∀ u, φ (V.bordism.inFace u) = x.inFace u := fun u => isEmptyElim u
  set V₁ := V.transport hV.isOrientationPreserving hin hV.outFace hcar
  have hKim := image_eq_core (θ := σ) hK hKb
  have hKBim := image_eq_core (θ := x.compTubes N.bordism σ) hKB hKBb
  have hV₁ : V₁.HasAdaptedCollar := by
    refine hx.union_left _ hd ?_
    rw [FramedLink.image_toRibbonGraph, hKim]
    refine disjoint_left.2 fun p hp hm => disjoint_left.1 hx0 hm ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact Subsingleton.elim i 0 ▸ hi
  obtain ⟨CU, ΦU, hCU⟩ := exists_isCollarGluing V₁ N hV₁ hN
  refine ⟨CU, ⟨V₁, N, CU, V.isDiffeomorphic_transport _ _ _ _, isDiffeomorphic_refl _,
    isDiffeomorphic_refl _, hCU.isGluing⟩, hCU.weight, ΦU.symm,
    hCU.isOrientationPreserving.symm_diffeomorph, ?_⟩
  set Γ := x.gluing N.bordism
  set Γ' := W.bordism.gluing N.bordism
  have hinld : ∀ p, Injective (mfderiv (collarModel 2) (collarModel 2) Γ.inl p) := fun p =>
    (PreservesOrientation.bijective (x.isOrientationPreserving_gluing_inl N.bordism p)).1
  have hdB : Disjoint (KB.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      fun _ => U).1.image GB.image := by
    rw [FramedLink.image_toRibbonGraph, hKBim]
    refine disjoint_left.2 fun p hp hm => disjoint_left.1 hGd hm ?_
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hp
    exact ⟨(z, 0), by rw [Subsingleton.elim i 0]⟩
  have hcarU : IsCarriedBy ΦU.symm CU.graph ((KB.toRibbonGraph
      (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1.union GB hdB) := by
    have hd₁ : MDifferentiable (collarModel 2) (collarModel 2) ΦU.symm :=
      ΦU.symm.mdifferentiable (by simp)
    refine isCarriedBy_of_strandsAlong_eq ΦU.symm.contMDiff ΦU.symm.injective
      (fun p => (ΦU.symm.mfderivToContinuousLinearEquiv (by simp) p).injective) ?_ ?_
    · refine (strandsAlong_comp_eq_image (T := CU.graph) (h := id) (g := ΦU.symm)
        fun _ _ _ _ => ⟨mdifferentiableAt_id, hd₁ _⟩).trans ?_
      rw [hCU.strands, Set.image_union, strandsAlong_id_graphUnion, hGs]
      refine (congrArg₂ (· ∪ ·) ?_ ?_).trans (union_assoc _ _ _)
      · rw [← strandsAlong_comp_eq_image fun _ _ _ _ =>
          ⟨(contMDiff_left (M₂ := N) ΦU).mdifferentiable (by simp) _, hd₁ _⟩]
        refine (congrArg (fun f => V₁.graph.strandsAlong (collarModel 2) f univ)
          (funext fun u => ΦU.symm_apply_apply _)).trans ?_
        refine (strandsAlong_comp_eq_image (T := V₁.graph) (h := id) (g := Γ.inl)
          fun _ _ _ _ => ⟨mdifferentiableAt_id,
            (x.contMDiff_gluing_inl N.bordism).mdifferentiable (by simp) _⟩).trans ?_
        rw [strandsAlong_id_graphUnion, Set.image_union, ← strandsAlong_comp_eq_image
          fun _ _ _ _ => ⟨mdifferentiableAt_id,
            (x.contMDiff_gluing_inl N.bordism).mdifferentiable (by simp) _⟩,
          ← strandsAlong_comp_eq_image fun _ _ _ _ => ⟨mdifferentiableAt_id,
            (x.contMDiff_gluing_inl N.bordism).mdifferentiable (by simp) _⟩]
        refine congrArg (· ∪ _) (FramedLink.strandsAlong_toRibbonGraph_of_band
          (x.contMDiff_gluing_inl N.bordism) Γ.inl_injective hinld K KB
          (finCongr (hK.trans hKB.symm)) (fun i t => ?_) U)
        rw [hKBb, hKb]
        exact tangentMap_comp_at (g := Γ.inl) (f := σ 0 ∘ Link.tubeCover) _
          ((x.contMDiff_gluing_inl N.bordism).mdifferentiable (by simp) _)
          (((CircleSurgery.isLocalDiffeomorph_tubeCover _).comp _ _
            ((h.gluing.link.tube 0).isLocalDiffeomorph _)).mdifferentiableAt (by simp))
      · rw [← strandsAlong_comp_eq_image fun _ _ _ _ =>
          ⟨(contMDiff_right (M₁ := V₁) ΦU).mdifferentiable (by simp) _, hd₁ _⟩]
        exact congrArg (fun f => N.graph.strandsAlong (collarModel 2) f univ)
          (funext fun u => ΦU.symm_apply_apply _)
    · refine (CU.graph.couponsAlong_comp id ΦU.symm).trans ?_
      rw [hCU.coupons, Set.image_union, ← couponsAlong_comp, ← couponsAlong_comp,
        couponsAlong_id_graphUnion, hGcp]
      refine (congrArg₂ (· ∪ ·) ?_ (congrArg N.graph.couponsAlong
        (funext fun u => ΦU.symm_apply_apply _))).trans (union_assoc _ _ _)
      refine (congrArg V₁.graph.couponsAlong (funext fun u => ΦU.symm_apply_apply _)).trans ?_
      refine (V₁.graph.couponsAlong_comp id Γ.inl).trans ?_
      rw [couponsAlong_id_graphUnion, Set.image_union, ← couponsAlong_comp, ← couponsAlong_comp]
      exact congrArg₂ (· ∪ ·) ((range_eq_empty_iff.2 ⟨fun c => Fin.elim0 c⟩).trans
        (range_eq_empty_iff.2 ⟨fun c => Fin.elim0 c⟩).symm) rfl
  refine ⟨⟨hdB, hcarU⟩, ?_⟩
  -- points off the graph of the composite
  have hmiss : ∀ p : CU.Complement, ΦU.symm p.1 ∈ (⋃ i, coreCircle (x.compTubes N.bordism σ i))ᶜ ∧
      ΦU.symm p.1 ∉ GB.image := fun p => by
    have key : ΦU.symm p.1 ∉ ((KB.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
        fun _ => U).1.union GB hdB).image := fun hm => by
      obtain ⟨q, hq, hqe⟩ := hcarU.image_eq.ge hm
      exact p.2 (ΦU.symm.injective hqe ▸ hq)
    rw [EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph, hKBim] at key
    exact ⟨fun h => key (.inl h), fun h => key (.inr h)⟩
  let R : C(CU.Complement, C.Complement) :=
    ⟨fun p => ⟨Ψ (ΦU.symm p.1), fun hm => by
        obtain ⟨q, hq, hqe⟩ := hGBC.image_eq.ge hm
        have hqO : q ∈ (⋃ i, coreCircle (x.compTubes N.bordism σ i))ᶜ := fun hc => by
          obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
          exact disjoint_left.1 hGd hq ⟨(z, 0), by rw [← hz, Subsingleton.elim i 0]⟩
        exact (hmiss p).2 (hsur.gluing.injOn hqO (hmiss p).1 hqe ▸ hq)⟩,
      (continuous_iff_continuousAt.2 fun p => ContinuousAt.comp
        (g := Ψ) (f := fun q : CU.Complement => ΦU.symm q.1)
        (hsur.isLocalDiffeomorphAt (hmiss p).1).contMDiffAt.continuousAt
        (ΦU.symm.continuous.comp continuous_subtype_val).continuousAt).subtype_mk _⟩
  refine ⟨R, fun p => rfl, ?_⟩
  obtain ⟨c₀, ⟨a₁, ha₁s, ha₁, hc₁⟩, ⟨a₂, ha₂s, ha₂, hc₂⟩, hc₀⟩ := hC.exists_class
  obtain ⟨cU, ⟨f₁, hf₁s, hf₁, hd₁⟩, ⟨f₂, hf₂s, hf₂, hd₂⟩, hcU⟩ := hCU.exists_class
  have houtO : ∀ y, x.outFace y ∈ (⋃ i, coreCircle (σ i))ᶜ :=
    x.outCollar_zero_mem_coresExterior h.range_subset
  have hψout : ∀ y, ψ (x.outFace y) = W.bordism.outFace y := fun y =>
    (h.comp_outCollar y).self_of_nhds
  have hR : MapsTo R
      (Subtype.val ⁻¹' (CU.basePoints ∪ (ΦU ∘ Γ.inl) '' (x.outFace '' range S.basePoint)))
      (Subtype.val ⁻¹' (C.basePoints ∪ (Φ ∘ Γ'.inl) ''
        (W.bordism.outFace '' range S.basePoint))) := by
    rintro p ((⟨u, -, -⟩ | ⟨u, -, -⟩) | ⟨_, ⟨y, hy, rfl⟩, hpu⟩)
    · exact isEmptyElim u
    · exact isEmptyElim u
    · refine .inr ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      show Φ (Γ'.inl (W.bordism.outFace y)) = Ψ (ΦU.symm p.1)
      rw [← hpu, ← hψout, ← hΨl _ (houtO y)]
      exact congrArg Ψ (ΦU.symm_apply_apply _).symm
  have hV₁W : ∀ p : V₁.Complement, p.1 ∈ (⋃ i, coreCircle (σ i))ᶜ ∧ p.1 ∉ G.image := fun p => by
    have key : p.1 ∉ K.image ∪ G.image := fun hm =>
      p.2 ((EmbeddedRibbonGraph.image_union _ _ hd).ge (by
        rwa [FramedLink.image_toRibbonGraph]))
    exact ⟨fun h => key (.inl (hKim.ge h)), fun h => key (.inr h)⟩
  have hGO : ∀ q ∈ G.image, q ∈ (⋃ i, coreCircle (σ i))ᶜ := fun q hq hm =>
    disjoint_left.1 hd (by rw [FramedLink.image_toRibbonGraph, hKim]; exact hm) hq
  have hoff : ∀ p : ↥(K.image ∪ G.image)ᶜ, p.1 ∈ (⋃ i, coreCircle (σ i))ᶜ := fun p hm =>
    p.2 (.inl (hKim.ge hm))
  let gW : C(↥(K.image ∪ G.image)ᶜ, W.Complement) :=
    ⟨fun p => ⟨ψ p.1, fun hm => by
        obtain ⟨q, hq, hqe⟩ := hGW.image_eq.ge hm
        exact p.2 (.inr (h.gluing.injOn (hGO q hq) (hoff p) hqe ▸ hq))⟩,
      (continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := ψ) (f := Subtype.val)
        (h.isLocalDiffeomorphAt (hoff p)).contMDiffAt.continuousAt
        continuous_subtype_val.continuousAt).subtype_mk _⟩
  let fV : C(↥(K.image ∪ G.image)ᶜ, V.Complement) :=
    ⟨fun p => ⟨φ.symm p.1, fun hm => p.2 (by
        have := hcar.image_eq.subset ⟨_, hm, rfl⟩
        rwa [φ.apply_symm_apply, EmbeddedRibbonGraph.image_union,
          FramedLink.image_toRibbonGraph] at this)⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ι : C(V₁.Complement, ↥(K.image ∪ G.image)ᶜ) :=
    ⟨fun p => ⟨p.1, fun hm => hm.elim (fun h => (hV₁W p).1 (hKim.le h)) (hV₁W p).2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hfV : MapsTo fV (Subtype.val ⁻¹' (x.outFace '' range S.basePoint))
      (Subtype.val ⁻¹' V.basePoints) := by
    rintro p ⟨y, hy, e⟩
    exact .inr ⟨y, hy, (φ.symm_apply_eq.2 (e.symm.trans (hV.outFace y).symm)).symm⟩
  have hgW : MapsTo gW (Subtype.val ⁻¹' (x.outFace '' range S.basePoint))
      (Subtype.val ⁻¹' W.basePoints) := by
    rintro p ⟨y, hy, e⟩
    exact .inr ⟨y, hy, ((congrArg ψ e).symm.trans (hψout y)).symm⟩
  have hι : MapsTo ι (Subtype.val ⁻¹' V₁.basePoints)
      (Subtype.val ⁻¹' (x.outFace '' range S.basePoint)) := by
    rintro p (⟨u, -, -⟩ | hp)
    exacts [isEmptyElim u, hp]
  have homega : V₁.omega = RelativeCohomologyOne.map (gW.comp ι) (hgW.comp hι) W.omega := by
    rw [V.omega_transport hV.isOrientationPreserving hin hV.outFace hcar (fV.comp ι)
      (hfV.comp hι) fun p => φ.apply_symm_apply _, ← RelativeCohomologyOne.map_map ι hι fV hfV,
      hV.omega_eq fV gW hfV hgW (fun p => φ.apply_symm_apply _) fun p => rfl,
      RelativeCohomologyOne.map_map]
  have hkey : cU = RelativeCohomologyOne.map R hR c₀ := by
    refine eq_of_restrict_halves (M₁ := V₁) (M₂ := N)
      (contMDiff_left (M₁ := V₁) (M₂ := N) ΦU).continuous
      (ΦU.injective.comp Γ.inl_injective)
      (contMDiff_right (M₁ := V₁) (M₂ := N) ΦU).continuous
      (ΦU.injective.comp Γ.inr_injective)
      (range_union (M₁ := V₁) (M₂ := N) ΦU) (range_inter (M₁ := V₁) (M₂ := N) ΦU)
      (fun y => congrArg ΦU (Γ.inl_collar_zero y))
      (fun y => (hCU.inCollar (y, 0)).symm) (fun y => (hCU.outCollar (y, 0)).symm) hCU.image
      _ _ f₁ hf₁ hf₁s f₂ hf₂ hf₂s ?_ ?_
    · rw [hd₁, homega, ← hc₁, RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map]
      refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ c₀
      refine (ha₁ _).trans ((hΨl _ (hV₁W p).1).symm.trans ?_)
      exact congrArg Ψ ((ΦU.symm_apply_apply _).symm.trans (congrArg ΦU.symm (hf₁ p).symm))
    · rw [hd₂, ← hc₂, RelativeCohomologyOne.map_map]
      refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ c₀
      refine (ha₂ _).trans ((hΨr _).symm.trans ?_)
      exact congrArg Ψ ((ΦU.symm_apply_apply _).symm.trans (congrArg ΦU.symm (hf₂ p).symm))
  intro c
  rw [← hc₀, ← hcU, hkey]
  refine (RelativeCohomologyOne.toHomologyHom_map _ _ c₀ _).trans (Eq.trans ?_
    ((RelativeCohomologyOne.toHomologyHom_map _ _ _ c).trans
      (RelativeCohomologyOne.toHomologyHom_map R hR c₀ _)).symm)
  rw [← singularHomologyMap_comp, ← singularHomologyMap_comp]
  rfl

/-- The surgery trade when the collars are adapted to the two graphs and miss the core: the
vector of a state diffeomorphic to the surgered one is a multiple of the sum of those of the core
fillings. -/
theorem exists_vector_eq_of_adapted (hr : ¬ 4 ∣ r) {P : StatePairing r} (hP : IsStatePairing P)
    {W₀ : DecoratedCobordism (DecoratedSurface.empty r) S} (hW₀ : W₀.IsDiffeomorphic W)
    (hW : W.HasAdaptedCollar) (h : x.IsSurgeryAlong W.bordism σ τ ψ)
    (hG : Disjoint G.image (range (σ 0))) (hGW : IsCarriedBy ψ G W.graph)
    (hGs : G.strandsAlong (collarModel 2) ψ univ = W.graph.strandsAlong (collarModel 2) id univ)
    (hGcp : G.couponsAlong ψ = W.graph.couponsAlong id)
    (hx : x.HasAdaptedEnds G S.endPoints) (hx0 : Disjoint (range x.outCollar) (coreCircle (σ 0)))
    (hK : K.numComponents = 1) (hKb : ∀ i t, K.band i t = x.straightCore (σ 0) t)
    {γ : C(Circle, W.Complement)} {z : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hγ : ∀ w : Circle, (γ w : W.Carrier) = ψ (σ 0 (1, (w : ℂ))))
    (hz : RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass γ) = z)
    {Ω : UnrolledWeightModule r →₀ ℂ} (hΩ : IsKirbyColour r z Ω)
    {V : UnrolledWeightModule r → DecoratedCobordism (DecoratedSurface.empty r) S} {w : ℤ}
    (hV : ∀ U ∈ Ω.support, (V U).weight = w ∧
      ∃ φ, IsCoreFilling W ψ G K (fun _ => U) (V U) φ) :
    ∃ a : ℂ, a ≠ 0 ∧ universalSpace.vector (P S) W₀ =
      a • ∑ U ∈ Ω.support, Ω U • universalSpace.vector (P S) (V U) := by
  classical
  let xw : WeightedBordism (DecoratedSurface.empty r).toExtendedSurface S.toExtendedSurface :=
    ⟨x, w⟩
  obtain ⟨s, hs⟩ := WeightedBordism.exists_weight_shift xw W.toWeightedBordism h
  have hl0 : cgpLambda r ≠ 0 := fun h0 => by
    have := cgpDelta_mul_cgpLambda_mul_deltaMinus (r := r) hr
    simp [h0] at this
  have hδ0 : cgpDelta r ≠ 0 := fun h0 => by
    have := cgpDelta_mul_cgpLambda_mul_deltaMinus (r := r) hr
    simp [h0] at this
  refine ⟨cgpLambda r * cgpDelta r ^ s, mul_ne_zero hl0 (zpow_ne_zero _ hδ0),
    universalSpace.ext_evaluate fun M => ?_⟩
  obtain ⟨N', hMN, -, hN'⟩ := M.exists_adaptedCollars
  obtain ⟨C, Φ, hC⟩ := exists_isCollarGluing W N' hW hN'
  obtain ⟨ρ, Ψ, hsur, hΨl, hΨr, GB, hGn, hGd, hGC, hGBs, hGBc⟩ :=
    exists_gluingData h hG hGW hGs hGcp hC
  obtain ⟨KB, e, hKBb, -⟩ := (x.comp N'.bordism).exists_coreLink
    (σ := x.compTubes N'.bordism σ) (fun i => (hsur.gluing.link.tube i).isLocalDiffeomorph)
    (fun i => (hsur.gluing.link.tube i).isOpenEmbedding.injective) hsur.gluing.link.disjoint
  have hKBn : KB.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  have hKBb' : ∀ i t, KB.band i t =
      (x.comp N'.bordism).straightCore (x.compTubes N'.bordism σ 0) t := fun i t => by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [hKBb, Subsingleton.elim j 0]
  have hcomp := fun U (hU : U ∈ Ω.support) => exists_coreComposite (U := U) h hGW hx hx0 hN' hK
    hKb (hV U hU).2.choose_spec hC hsur hΨl hΨr hGd hGC hGBs hGBc hKBn hKBb'
  obtain ⟨U₀, hU₀⟩ := hΩ.exists_mem_support
  choose CU hCUc hCUw φU hφU hcarU J hJ hJω using hcomp
  let CU' : UnrolledWeightModule r →
      DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
    fun U => if hU : U ∈ Ω.support then CU U hU else CU U₀ hU₀
  have hCU' : ∀ U (hU : U ∈ Ω.support), CU' U = CU U hU := fun U hU => dif_pos hU
  set w' := w + N'.weight - maslovIndex S.surface.cupForm
    (x.pushLagrangian (DecoratedSurface.empty r).lagrangian) S.lagrangian
    (N'.bordism.pullLagrangian (DecoratedSurface.empty r).lagrangian)
  have hCUall : ∀ U ∈ Ω.support, (CU' U).weight = w' ∧
      ∃ φ : (CU' U).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (x.comp N'.bordism).carrier,
        IsOrientationPreserving (CU' U).bordism.orientation (x.comp N'.bordism).orientation φ ∧
        (∃ h, IsCarriedBy φ (CU' U).graph ((KB.toRibbonGraph
          (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1.union GB h)) ∧
        ∃ J : C((CU' U).Complement, C.Complement), (∀ p, (J p : C.Carrier) = Ψ (φ p.1)) ∧
          ∀ c, RelativeCohomologyOne.toHomologyHom C.omega (singularHomologyMap 1 J c) =
            RelativeCohomologyOne.toHomologyHom (CU' U).omega c := fun U hU => by
    rw [hCU' U hU]
    exact ⟨by rw [hCUw U hU, (hV U hU).1], φU U hU, hφU U hU, hcarU U hU, J U hU, hJ U hU,
      hJω U hU⟩
  have hzC : ∀ b : C(Circle, C.Complement),
      (∀ v : Circle, (b v : C.Carrier) = Ψ (x.compTubes N'.bordism σ 0 (1, (v : ℂ)))) →
        RelativeCohomologyOne.toHomologyHom C.omega (loopHomologyClass b) = z := fun b hb => by
    obtain ⟨c₀, ⟨a₁, ha₁s, ha₁, hc₁⟩, -, hc₀⟩ := hC.exists_class
    have hba : b = a₁.comp γ := ContinuousMap.ext fun v => Subtype.ext <| by
      refine (hb v).trans ((hΨl _ fun hm => ?_).trans
        ((congrArg (Φ ∘ (W.bordism.gluing N'.bordism).inl) (hγ v)).symm.trans (ha₁ (γ v)).symm))
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      rw [Subsingleton.elim i 0] at hi
      exact (h.gluing.link.tube 0).notMem (p := (1, (v : ℂ))) (Circle.coe_ne_zero v) hi
    rw [← hz, ← hc₁, ← hc₀]
    refine (RelativeCohomologyOne.toHomologyHom_map _ _ c₀ _).trans
      (Eq.trans ?_ (RelativeCohomologyOne.toHomologyHom_map a₁ ha₁s c₀ _).symm)
    rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass, hba]
    rfl
  obtain ⟨Z, f, θ₀, hθ, k, A, hf, hfi, hfθ, hA, hval, hformula⟩ :=
    exists_zValue_of_surgeryTrade (ColouredTriple.existsUnique_isExtendedCGPInvariant hr)
      (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr)
      (fun X hc _ => X.exists_surgery_isReadBy hc)
      (fun X L τ ψ σ T g Ω hτ hg hR hX hn hgen hΩ =>
        hR.isCGPInvariant_valueWithLoops hr hX hτ hg hn hgen hΩ)
      hr hsur.gluing hGn hGd hGC hKBn hKBb' hΩ
      hCUall hzC
  have hw := hs ⟨N'.bordism, N'.weight⟩ f hf hfi θ₀ hθ hfθ A hA hval
  have hexp : C.weight - w' -
      (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁) = s := by
    have hCw : C.weight = (W.toWeightedBordism.comp
      (⟨N'.bordism, N'.weight⟩ : WeightedBordism _ _)).weight := hC.weight
    rw [hCw.trans hw]
    show w' + s + _ - w' - _ = s
    ring
  have hvalues := hformula (P S M W₀) (fun U => P S M (V U))
    ((hP S M W₀).2 C ⟨W, N', C, hW₀, hMN, isDiffeomorphic_refl _, hC.isGluing⟩)
    fun U hU => (hP S M (V U)).2 _ (by
      rw [hCU' U hU]
      obtain ⟨N₁, N₂, N₀, h₁, h₂, h₃, h₄⟩ := hCUc U hU
      exact ⟨N₁, N₂, N₀, h₁, hMN.trans h₂, h₃, h₄⟩)
  rw [hexp] at hvalues
  simp only [map_smul, map_sum, universalSpace.evaluate_vector, smul_eq_mul]
  exact hvalues

end Canon.DecoratedCobordism

end

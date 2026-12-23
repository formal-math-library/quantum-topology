import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.Definition
import Canon.Other.Proofs.Lemmas.Topology.ConnectedPartition

/-!
# Shadows carried by a motion of the surface

When a motion of the surface carries the shadows of all but some trivial components of one link
without crossing onto the shadow of another, both have the same multicurve and the first has that
many trivial components more.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {p : M → F} {L L' : FramedLink J M}

namespace SimpleClosedCurve

/-- The curve moved by one stage of a motion. -/
def move (γ : SimpleClosedCurve I F) (T : LinkMotion I F) (s : ℝ) : SimpleClosedCurve I F where
  toFun t := T.toFun s (γ t)
  contMDiff_toFun := (T.contMDiff_toFun_apply s).comp γ.contMDiff_toFun
  periodic t := congrArg (T.toFun s) (γ.periodic t)
  injective_mod u v e := γ.injective_mod u v ((LeftInverse.injective (T.left_inv s)) e)
  immersion t h0 := γ.immersion t <| T.injective_mfderiv s (γ t) <| by
    rw [show (fun u => T.toFun s (γ u)) = T.toFun s ∘ γ.toFun from rfl,
      mfderiv_comp t ((T.contMDiff_toFun_apply s).mdifferentiableAt (by simp))
        (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h0
    exact h0.trans (map_zero _).symm

end SimpleClosedCurve

namespace FramedLink

/-- A stage of a motion is a homeomorphism. -/
def _root_.Canon.LinkMotion.stage (T : LinkMotion I F) (s : ℝ) : F ≃ₜ F where
  toFun := T.toFun s
  invFun := T.invFun s
  left_inv := T.left_inv s
  right_inv := T.right_inv s
  continuous_toFun := (T.contMDiff_toFun_apply s).continuous
  continuous_invFun := (T.contMDiff_invFun_apply s).continuous

variable [T2Space F]

omit [ChartedSpace H F] [T2Space F] in
/-- The shadow of a component is connected. -/
lemma isConnected_shadowRange (hp : Continuous p) (i : Fin L.numComponents) :
    IsConnected (L.shadowRange p i) :=
  isConnected_range (hp.comp (L.continuous_curve i))

omit [ChartedSpace H F] in
/-- The shadow of a component is closed. -/
lemma isClosed_shadowRange (hp : Continuous p) (i : Fin L.numComponents) :
    IsClosed (L.shadowRange p i) := by
  have : L.shadowRange p i = p '' range (L.curve i) := range_comp _ _
  rw [this]
  exact (Function.Periodic.compact_of_continuous (L.periodic_curve i) one_ne_zero
    (L.continuous_curve i) |>.image hp).isClosed

/-- A motion that carries the shadows of some components onto the shadow of a second link carries
each of them onto the shadow of one component. -/
theorem exists_equiv_of_transport (hp : Continuous p) (hc : L.shadowCrossings p = ∅)
    (hc' : L'.shadowCrossings p = ∅) {Z : Set (Fin L.numComponents)} (T : LinkMotion I F)
    (hT : T.toFun 1 '' (⋃ i ∈ Zᶜ, L.shadowRange p i) = ⋃ j, L'.shadowRange p j) :
    ∃ f : ↥(Zᶜ) ≃ Fin L'.numComponents,
      ∀ i : ↥(Zᶜ), T.toFun 1 '' L.shadowRange p i = L'.shadowRange p (f i) := by
  let e := T.stage 1
  have hd : Pairwise (Disjoint on L.shadowRange p) := fun i j h => disjoint_shadowRange hc h
  have hd' : Pairwise (Disjoint on L'.shadowRange p) := fun i j h => disjoint_shadowRange hc' h
  -- each shadow goes onto one shadow
  have hforth : ∀ i : ↥(Zᶜ), ∃ j, e '' L.shadowRange p i = L'.shadowRange p j := by
    rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_subset_of_subset_iUnion (isClosed_shadowRange hp) hd'
      ((isConnected_shadowRange (L := L) hp i).image e e.continuous.continuousOn)
      ((image_mono (subset_biUnion_of_mem (u := L.shadowRange p) hi)).trans (hT ▸ Subset.rfl))
    refine ⟨j, hj.antisymm ?_⟩
    have hsub : e.symm '' L'.shadowRange p j ⊆ ⋃ k : ↥(Zᶜ), L.shadowRange p k := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hT.symm.subset (mem_iUnion.2 ⟨j, hy⟩)
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨k, hk⟩, by
        rw [show e.symm (T.toFun 1 x) = x from e.symm_apply_apply x]; exact hxk⟩
    obtain ⟨k, hk⟩ := exists_subset_of_subset_iUnion (B := fun k : ↥(Zᶜ) => L.shadowRange p k)
      (fun k => isClosed_shadowRange hp _) (fun a b h => hd fun he => h (Subtype.ext he))
      ((isConnected_shadowRange (L := L') hp j).image _ e.symm.continuous.continuousOn) hsub
    obtain ⟨x, hx⟩ := (isConnected_shadowRange (L := L) hp i).nonempty
    have hki : (k : Fin L.numComponents) = i := by
      by_contra hne
      exact (hd hne).notMem_of_mem_left (hk ⟨e x, hj ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩) hx
    intro y hy
    exact ⟨e.symm y, hki ▸ hk ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  choose f hf using hforth
  have hinj : Injective f := fun a b hab => by
    by_contra hne
    have heq : e '' L.shadowRange p a = e '' L.shadowRange p b := by rw [hf a, hf b, hab]
    obtain ⟨x, hx⟩ := (isConnected_shadowRange (L := L) hp a).nonempty
    obtain ⟨x', hx', hxx⟩ := heq.subset ⟨x, hx, rfl⟩
    exact (hd fun h => hne (Subtype.ext h)).notMem_of_mem_left hx (e.injective hxx ▸ hx')
  have hsurj : Surjective f := fun j => by
    obtain ⟨y, hy⟩ := (isConnected_shadowRange (L := L') hp j).nonempty
    obtain ⟨x, hx, rfl⟩ := hT.symm.subset (mem_iUnion.2 ⟨j, hy⟩)
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
    refine ⟨⟨k, hk⟩, by_contra fun hne => ?_⟩
    exact (hd' hne).notMem_of_mem_left ((hf ⟨k, hk⟩).subset ⟨x, hxk, rfl⟩) hy
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- A motion that carries the shadows of the components outside a set of trivial ones onto the
shadow of a second link keeps the multicurve and matches the other components. -/
theorem shadow_transport (hp : ContMDiff J I ∞ p) (hL : L.IsRegularShadow I p)
    (hc : L.shadowCrossings p = ∅) (hL' : L'.IsRegularShadow I p)
    (hc' : L'.shadowCrossings p = ∅) {Z : Set (Fin L.numComponents)}
    (hZ : ∀ i ∈ Z, IsDiscBoundary (L.shadowRange p i)) (T : LinkMotion I F)
    (hT : T.toFun 1 '' (⋃ i ∈ Zᶜ, L.shadowRange p i) = ⋃ j, L'.shadowRange p j) :
    L.shadowMulticurve I p = L'.shadowMulticurve I p ∧
      L.numTrivial p = Z.ncard + L'.numTrivial p := by
  classical
  let e := T.stage 1
  obtain ⟨f, hf⟩ := exists_equiv_of_transport hp.continuous hc hc' T hT
  have hiff : ∀ i : ↥(Zᶜ),
      IsDiscBoundary (L'.shadowRange p (f i)) ↔ IsDiscBoundary (L.shadowRange p i) := fun i => by
    rw [← hf i]
    exact isDiscBoundary_image_iff e
  have hess : e '' L.essentialShadow p = L'.essentialShadow p := by
    simp only [essentialShadow, image_iUnion]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨f ⟨i, fun hiZ => hi (hZ i hiZ)⟩, fun h => hi ((hiff _).1 h), (hf _).subset hx⟩
    · rintro ⟨j, hj, hx⟩
      obtain ⟨i, rfl⟩ := f.surjective j
      exact ⟨i, fun h => hj ((hiff i).2 h), (hf i).symm.subset hx⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨D, ed, hD, hDc⟩ := exists_essentialDiagram hp hL hc
    obtain ⟨D', ed', hD', -⟩ := exists_essentialDiagram hp hL' hc'
    rw [shadowMulticurve_eq hD, shadowMulticurve_eq hD']
    refine Quot.sound ⟨fun k s => (D.component k).move T s, fun k => T.contMDiff_toFun.comp
      (contMDiff_fst.prodMk ((D.component k).contMDiff_toFun.comp contMDiff_snd)),
      fun s k l hkl => ?_, fun k => funext fun t => T.zero _, ?_⟩
    · simp only [SimpleClosedCurve.range, SimpleClosedCurve.move]
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact (D.disjoint hkl).notMem_of_mem_left ⟨u, rfl⟩
        ⟨v, (LeftInverse.injective (T.left_inv s)) hv⟩
    · rw [hD', ← hess, ← hD, SimpleDiagram.support, image_iUnion]
      exact iUnion_congr fun k => range_comp (T.toFun 1) (D.component k).toFun
  · have hsplit : {i | IsDiscBoundary (L.shadowRange p i)} =
        Z ∪ Subtype.val '' {i : ↥(Zᶜ) | IsDiscBoundary (L'.shadowRange p (f i))} := by
      ext i
      constructor
      · intro h
        by_cases hi : i ∈ Z
        exacts [.inl hi, .inr ⟨⟨i, hi⟩, (hiff _).2 h, rfl⟩]
      · rintro (hi | ⟨j, hj, rfl⟩)
        exacts [hZ i hi, (hiff j).1 hj]
    have hdisj : Disjoint Z
        (Subtype.val '' {i : ↥(Zᶜ) | IsDiscBoundary (L'.shadowRange p (f i))}) :=
      Set.disjoint_left.2 fun i hi hi' => by
        obtain ⟨j, -, rfl⟩ := hi'
        exact j.2 hi
    rw [numTrivial, numTrivial, hsplit, ncard_union_eq hdisj (toFinite _) (toFinite _),
      ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    exact ncard_preimage_of_injective_subset_range (s := {j | IsDiscBoundary (L'.shadowRange p j)})
      f.injective (by simp [f.surjective.range_eq])

end FramedLink

end Canon

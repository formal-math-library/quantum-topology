import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderTwistPair
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback

/-!
# Readings of twisted triples

A triple read in space through a surgery stays read through the same surgery after the twists along
two discs in space that miss the link: the graph in space is twisted, and only the degrees of the
link may change.

## Main results

* `Canon.cylinderTwist_comp`
* `Canon.ColouredTriple.IsReadBy.exists_pairTwist`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map injective on a set that holds a copy of space intertwines the twist of the copy with
that of its image. -/
lemma cylinderTwist_comp {X Y : Type*} {ψ : X → Y} {U : Set X} (hψ : InjOn ψ U) {φ : E3 → X}
    (hφ : Injective φ) (hU : range φ ⊆ U) (n : ℤ) {x : X} (hx : x ∈ U) :
    cylinderTwist (ψ ∘ φ) n (ψ x) = ψ (cylinderTwist φ n x) := by
  have hi : Injective (ψ ∘ φ) := fun a b h ↦ hφ (hψ (hU ⟨a, rfl⟩) (hU ⟨b, rfl⟩) h)
  by_cases hr : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hr
    rw [cylinderTwist_apply hφ, show ψ (φ p) = (ψ ∘ φ) p from rfl, cylinderTwist_apply hi]
    rfl
  · rw [show cylinderTwist φ n x = x from extend_apply' _ _ _ hr]
    refine extend_apply' _ _ _ ?_
    rintro ⟨p, hp⟩
    exact hr ⟨p, hψ (hU ⟨p, rfl⟩) hx hp⟩

/-- The twist of a copy of space keeps every set that holds the copy. -/
lemma cylinderTwist_mem {X : Type*} {φ : E3 → X} (hφ : Injective φ) {U : Set X}
    (hU : range φ ⊆ U) (n : ℤ) {x : X} (hx : x ∈ U) : cylinderTwist φ n x ∈ U := by
  by_cases hr : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hr
    exact hU ⟨_, (cylinderTwist_apply hφ n p).symm⟩
  · rwa [show cylinderTwist φ n x = x from extend_apply' _ _ _ hr]

variable {r : ℕ} [r.AtLeastTwo]

/-- The graph of a triple twisted along two discs that miss the link of a surgery is read through
the same surgery from the graph in space twisted along the discs. -/
theorem ColouredTriple.IsReadBy.exists_pairTwist {X : ColouredTriple r} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {T : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ T g)
    {φa φb : E3 → E3} {θa θb : ℂ} (ha : T.IsTwistAxis φa θa) (hb : T.IsTwistAxis φb θb)
    (hLa : Disjoint L.toLink.image (range φa)) (hLb : Disjoint L.toLink.image (range φb))
    (m n : ℤ)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} (hG : G.numEnds = 0)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist (ψ ∘ toSphereThree ∘ φa) m ∘
      cylinderTwist (ψ ∘ toSphereThree ∘ φb) n) X.graph G)
    (ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (T₂ : SpaceRibbonGraph r) (g₂ : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φa m ∘ cylinderTwist φb n) T.1 T₂.1 ∧
        (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsReadBy L ψ T₂ g₂ := by
  set U : Set E3 := L.toLink.imageᶜ
  have hinj := hg.injOn_comp_toSphereThree
  have hUa : range φa ⊆ U := fun x hx ↦ disjoint_right.1 hLa hx
  have hUb : range φb ⊆ U := fun x hx ↦ disjoint_right.1 hLb hx
  have hUo : IsOpen U := L.toLink.isCompact_image.isClosed.isOpen_compl
  have hTU : T.1.image ⊆ U := fun x hx ↦ disjoint_right.1 hR.disjoint hx
  set Va : Set E3 := (φa '' twistWall)ᶜ
  set Vb : Set E3 := (φb '' twistWall)ᶜ
  have hTa : T.1.image ⊆ Va := fun x hx ↦ disjoint_left.1 ha.disjoint_image_twistWall hx
  have hTb : T.1.image ⊆ Vb := fun x hx ↦ disjoint_left.1 hb.disjoint_image_twistWall hx
  have hla : ∀ k, ∀ x ∈ Va, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist φa k) x :=
    fun k x hx ↦ isLocalDiffeomorphAt_cylinderTwist ha.isLocalDiffeomorphAt ha.injective k hx
  have hlb : ∀ k, ∀ x ∈ Vb, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist φb k) x :=
    fun k x hx ↦ isLocalDiffeomorphAt_cylinderTwist hb.isLocalDiffeomorphAt hb.injective k hx
  obtain ⟨T₁, hn₁, hT₁⟩ := exists_isCarriedBy_cylinderTwist hb.isLocalDiffeomorphAt hb.injective
    T.1 hb.disjoint_image_twistWall n
  have him₁ : T₁.image = T.1.image := hT₁.image_eq.symm.trans
    ((image_congr fun x hx ↦ hb.cylinderTwist_of_mem_image n hx).trans (image_id' _))
  obtain ⟨T₂, hn₂, hT₂⟩ := exists_isCarriedBy_cylinderTwist ha.isLocalDiffeomorphAt ha.injective
    T₁ (him₁.symm ▸ ha.disjoint_image_twistWall) m
  have him₂ : T₂.image = T.1.image := by
    rw [← hT₂.image_eq, him₁]
    exact (image_congr fun x hx ↦ ha.cylinderTwist_of_mem_image m hx).trans (image_id' _)
  have hcar : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φa m ∘ cylinderTwist φb n) T.1 T₂ :=
    hT₁.trans_of_contMDiffOn (fun x hx ↦ (hlb n x (hTb hx)).mdifferentiableAt (by simp))
      (isOpen_compl_image_twistWall ha.isLocalDiffeomorphAt) (him₁.trans_subset hTa)
      (fun x hx ↦ (hla m x hx).contMDiffAt.contMDiffWithinAt)
      (fun x hx ↦ (bijective_differential (hla m x (hTa (him₁.subset hx))) (by simp)).injective)
      hT₂
  set s : E3 → E3 := cylinderTwist φb (-n) ∘ cylinderTwist φa (-m)
  have hback : EmbeddedRibbonGraph.IsCarriedBy s T₂ T.1 := by
    have hV : IsOpen (Va ∩ cylinderTwist φa (-m) ⁻¹' Vb) := ContinuousOn.isOpen_inter_preimage
      (fun x hx ↦ (hla (-m) x hx).contMDiffAt.continuousAt.continuousWithinAt)
      (isOpen_compl_image_twistWall ha.isLocalDiffeomorphAt)
      (isOpen_compl_image_twistWall hb.isLocalDiffeomorphAt)
    have hmem : ∀ x ∈ T.1.image, x ∈ Va ∩ cylinderTwist φa (-m) ⁻¹' Vb := fun x hx ↦
      ⟨hTa hx, by rw [mem_preimage, ha.cylinderTwist_of_mem_image _ hx]; exact hTb hx⟩
    have hl : ∀ x ∈ Va ∩ cylinderTwist φa (-m) ⁻¹' Vb,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ s x := fun x hx ↦
      (hla _ x hx.1).comp (K := 𝓡 3) (P := E3) (hlb _ _ hx.2)
    refine hcar.symm_of_leftInverse hV (him₂.trans_subset hmem)
      (fun x hx ↦ (hl x hx).contMDiffAt.contMDiffWithinAt)
      (fun x hx ↦ (bijective_differential (hl x (hmem x (him₂.subset hx))) (by simp)).injective)
      fun x hx ↦ ⟨((hlb n x (hTb hx)).comp (K := 𝓡 3) (P := E3) (hla m _ (by
        rw [hb.cylinderTwist_of_mem_image n hx]; exact hTa hx))).mdifferentiableAt (by simp),
        .of_forall fun y ↦ ?_⟩
    show cylinderTwist φb (-n) (cylinderTwist φa (-m) (cylinderTwist φa m _)) = y
    rw [leftInverse_cylinderTwist ha.injective m, leftInverse_cylinderTwist hb.injective n]
  set Ψ : E3 → X.manifold.carrier := ψ ∘ toSphereThree
  set t : X.manifold.carrier → X.manifold.carrier :=
    cylinderTwist (Ψ ∘ φa) m ∘ cylinderTwist (Ψ ∘ φb) n
  have hconj : ∀ x ∈ U, t (Ψ x) = Ψ (cylinderTwist φa m (cylinderTwist φb n x)) := fun x hx ↦ by
    simp only [t, comp_apply]
    rw [cylinderTwist_comp hinj hb.injective hUb n hx,
      cylinderTwist_comp hinj ha.injective hUa m (cylinderTwist_mem hb.injective hUb n hx)]
  have hW : IsOpen (U ∩ Va ∩ Vb) := (hUo.inter
    (isOpen_compl_image_twistWall ha.isLocalDiffeomorphAt)).inter
      (isOpen_compl_image_twistWall hb.isLocalDiffeomorphAt)
  have hT₂U : T₂.image ⊆ U := him₂.trans_subset hTU
  have hΨ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x :=
    fun x hx ↦ hg.isLocalDiffeomorphAt_comp_toSphereThree hx
  set V : Set E3 := (U ∩ Vb) ∩ cylinderTwist φb n ⁻¹' Va
  have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun x hx ↦ (hlb n x hx.2).contMDiffAt.continuousAt.continuousWithinAt)
    (hUo.inter (isOpen_compl_image_twistWall hb.isLocalDiffeomorphAt))
    (isOpen_compl_image_twistWall ha.isLocalDiffeomorphAt)
  have hTV : T.1.image ⊆ V := fun x hx ↦
    ⟨⟨hTU hx, hTb hx⟩, by rw [mem_preimage, hb.cylinderTwist_of_mem_image n hx]; exact hTa hx⟩
  have hl : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (Ψ ∘ cylinderTwist φa m ∘ cylinderTwist φb n) x := fun x hx ↦
    ((hlb n x hx.1.2).comp (K := 𝓡 3) (P := E3) (hla m _ hx.2)).comp (K := 𝓡 3)
      (P := X.manifold.carrier) (hΨ _ (cylinderTwist_mem ha.injective hUa m
        (cylinderTwist_mem hb.injective hUb n hx.1.1)))
  have hev : ∀ x ∈ V, (t ∘ Ψ) =ᶠ[nhds x] Ψ ∘ cylinderTwist φa m ∘ cylinderTwist φb n :=
    fun x hx ↦ Filter.eventually_of_mem (hUo.mem_nhds hx.1.1) hconj
  have ht : ∀ y ∈ Ψ '' V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ t y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hΨ x hx.1.1).of_comp_right ((hl x hx).congr_of_eventuallyEq (hev x hx))
  have hΨV : IsOpen (Ψ '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, he⟩ := hΨ x hx.1.1
    refine Filter.mem_of_superset (((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hV.inter Φ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, hxΦ⟩, (he hxΦ).symm⟩)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, he hy.2⟩
  have hXV : X.graph.image ⊆ Ψ '' V := hR.carried.image_eq.symm.trans_subset (image_mono hTV)
  have hcT : EmbeddedRibbonGraph.IsCarriedBy (t ∘ Ψ) T.1 G :=
    hR.carried.trans_of_contMDiffOn (fun x hx ↦ (hΨ x (hTU hx)).mdifferentiableAt (by simp))
      hΨV hXV (fun y hy ↦ (ht y hy).contMDiffAt.contMDiffWithinAt)
      (fun y hy ↦ (bijective_differential (ht y (hXV hy)) (by simp)).injective) hc
  have hfin : EmbeddedRibbonGraph.IsCarriedBy Ψ T₂ G := by
    refine ((hback.trans_of_contMDiffOn (fun x hx ↦ ?_) hV hTV
      (fun x hx ↦ ((hl x hx).congr_of_eventuallyEq (hev x hx)).contMDiffAt.contMDiffWithinAt)
      (fun x hx ↦ (bijective_differential ((hl x (hTV hx)).congr_of_eventuallyEq
        (hev x (hTV hx))) (by simp)).injective) hcT).congr fun x hx ↦ ?_)
    · have hx' := him₂.subset hx
      exact ((hla (-m) x (hTa hx')).comp (K := 𝓡 3) (P := E3) (hlb (-n) _ (by
        rw [ha.cylinderTwist_of_mem_image _ hx']; exact hTb hx'))).mdifferentiableAt (by simp)
    · refine Filter.eventually_of_mem (hUo.mem_nhds (hT₂U hx)) fun y hy ↦ ?_
      show Ψ y = t (Ψ (cylinderTwist φb (-n) (cylinderTwist φa (-m) y)))
      rw [hconj _ (cylinderTwist_mem hb.injective hUb _ (cylinderTwist_mem ha.injective hUa _ hy))]
      have h1 := leftInverse_cylinderTwist hb.injective (-n) (cylinderTwist φa (-m) y)
      have h2 := leftInverse_cylinderTwist ha.injective (-m) y
      rw [neg_neg] at h1 h2
      rw [h1, h2]
  have hd₂ : Disjoint L.toLink.image T₂.image := him₂.symm ▸ hR.disjoint
  obtain ⟨g₂, hg₂⟩ := ColouredTriple.exists_isReadBy (X := ⟨X.manifold, G, hG, ω'⟩)
    (G := ⟨T₂, hn₂.trans (hn₁.trans T.2)⟩) hg hd₂ hfin
  exact ⟨⟨T₂, hn₂.trans (hn₁.trans T.2)⟩, g₂, hcar, hg₂⟩

end Canon

end

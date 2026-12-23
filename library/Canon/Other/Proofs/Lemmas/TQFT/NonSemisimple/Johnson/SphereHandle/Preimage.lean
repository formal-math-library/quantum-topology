import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Meridians of a graph carried by a surgery come from the sphere

A meridian of a strand of the image of a graph under the exterior map of a surgery is homologous,
off the image, to the image of a meridian in the sphere of a strand of the same colour.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_meridian_preimage`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Link.IsSurgeryGluing

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A meridian in the surgered manifold of a carried graph comes, up to homology off the graph,
from one in the sphere of a strand of the same colour. -/
theorem exists_meridian_preimage (g : L.IsSurgeryGluing o τ ψ σ)
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M}
    {G : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : Disjoint L.image G.image)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G T) {e : T.Strand}
    {γ : C(Circle, ↥T.imageᶜ)} (hγ : IsMeridianLoop o T.image (T.curve e) (T.domain e) γ) :
    ∃ (e₀ : G.Strand) (γ₀ : C(Circle, ↥(toSphereThree '' (L.image ∪ G.image))ᶜ)),
      G.strandColour e₀ = T.strandColour e ∧
      IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (L.image ∪ G.image))
        (fun t ↦ toSphereThree (G.curve e₀ t)) (G.domain e₀) γ₀ ∧
      ∀ γ' : C(Circle, ↥T.imageᶜ), (∀ w, (γ' w : M) = ψ (γ₀ w)) →
        loopHomologyClass γ' = loopHomologyClass γ := by
  set V := L.imageᶜ
  have hV : IsOpen V := L.isCompact_image.isClosed.isOpen_compl
  set P := ψ ∘ toSphereThree
  have hloc : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P x := fun x hx ↦
    g.isLocalDiffeomorphAt_comp_toSphereThree hx
  have hinj : InjOn P V := g.injOn_comp_toSphereThree
  have hnhds : ∀ x ∈ V, map P (𝓝 x) = 𝓝 (P x) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn P V) (P x) := fun x hx ↦ by
    have hb : Bijective (differential (𝓡 3) (𝓡 3) P x) :=
      bijective_differential (hloc x hx) (by simp)
    exact map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3) hV
      (fun y hy ↦ (hloc y hy).contMDiffAt.contMDiffWithinAt) hinj hx hb
  set W := P '' V
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, e⟩ ↦ by
    rw [← e, ← (hnhds x hx).1]
    exact image_mem_map (hV.mem_nhds hx)
  set F := invFunOn P V
  have hF : ∀ y ∈ W, F y ∈ V ∧ P (F y) = y := fun y hy ↦ invFunOn_pos hy
  have hFP : ∀ x ∈ V, F (P x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
  have hFs : ∀ y ∈ W, ContMDiffAt (𝓡 3) (𝓡 3) ∞ F y := fun y hy ↦ by
    have h := (hnhds _ (hF y hy).1).2
    rwa [(hF y hy).2] at h
  have hFl : ∀ y ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y := fun y hy ↦
    (hloc _ (hF y hy).1).of_comp (hFs y hy).continuousAt
      (((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph y).congr_of_eventuallyEq
        ((hW.eventually_mem hy).mono fun z hz ↦ (hF z hz).2))
  have hGV : G.image ⊆ V := disjoint_right.1 hd
  have hTW : T.image ⊆ W := hc.image_eq ▸ image_mono hGV
  have hsymm : EmbeddedRibbonGraph.IsCarriedBy F T G :=
    hc.symm_of_leftInverse hW hTW (fun y hy ↦ (hFs y hy).contMDiffWithinAt)
      (fun y hy ↦ (bijective_differential (hFl y (hTW hy)) (by simp)).1) fun x hx ↦
        ⟨(hloc x (hGV hx)).mdifferentiableAt (by simp),
          (hV.eventually_mem (hGV hx)).mono fun z hz ↦ hFP z hz⟩
  obtain ⟨e₀, ρ, hρ, hρc, hD, hcol, hcur⟩ := hsymm.exists_strand e
  have hpiece : ∀ t ∈ T.domain e, T.curve e t ∈ W := fun t ht ↦
    hTW (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
  obtain ⟨γ₁, ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h6⟩, hhom, -⟩ :=
    hγ.exists_avoiding hW.isClosed_compl fun t ht h ↦ h (hpiece t ht)
  have hφW : ∀ x, φ x ∈ W := fun x ↦ by
    by_contra hn
    obtain ⟨hx0, hx1⟩ := (h4 x).1 (.inr hn)
    rw [show x = !₂[0, 0, x 2] by ext k; fin_cases k <;> simp [hx0, hx1], (hsa _).2] at hn
    exact hn (hpiece _ (hsa _).1)
  set φ₀ := fun x ↦ toSphereThree (F (φ x))
  have hl₀ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ₀ x := fun x ↦
    ((h1 x).comp (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3)) (hFl _ (hφW x))).comp (K := 𝓡 3)
      (P := SphereThree)
      (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  have hout : ∀ x, φ₀ x ∉ L.sphereImage := fun x h ↦
    (hF _ (hφW x)).1 (toSphereThree_injective.mem_set_image.1 h)
  have hψφ : ψ ∘ φ₀ = φ := funext fun x ↦ (hF _ (hφW x)).2
  have hi₀ : Injective φ₀ := fun x y h ↦
    h2 (((congrFun hψφ x).symm.trans (congrArg ψ h)).trans (congrFun hψφ y))
  have hmem : ∀ x, φ₀ x ∈ toSphereThree '' (L.image ∪ G.image) ↔ x 0 = 0 ∧ x 1 = 0 := fun x ↦ by
    rw [toSphereThree_injective.mem_set_image, mem_union, or_iff_right (hF _ (hφW x)).1, ← h4 x,
      mem_union, or_iff_left (show φ x ∉ Wᶜ from not_not_intro (hφW x)), ← hc.image_eq]
    refine ⟨fun h ↦ ⟨_, h, (hF _ (hφW x)).2⟩, ?_⟩
    rintro ⟨y, hy, e⟩
    rwa [← e, hFP y (hGV hy)]
  have hw₀ : ∀ w : Circle, φ₀ !₂[(w : ℂ).re, (w : ℂ).im, 0] ∉
      toSphereThree '' (L.image ∪ G.image) := fun w h ↦ by
    obtain ⟨ha, hb⟩ := (hmem _).1 h
    simp at ha hb
    exact Circle.coe_ne_zero w (Complex.ext ha hb)
  have hφ₀c : Continuous φ₀ := continuous_iff_continuousAt.2 fun x ↦
    (hl₀ x).contMDiffAt.continuousAt
  let γ₀ : C(Circle, ↥(toSphereThree '' (L.image ∪ G.image))ᶜ) := ⟨fun w ↦ ⟨_, hw₀ w⟩,
    (hφ₀c.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ by fin_cases j <;> simp <;> fun_prop))).subtype_mk _⟩
  refine ⟨e₀, γ₀, hcol, ⟨φ₀, hl₀, hi₀, fun x ↦ ?_, hmem, ⟨ρ ∘ s, hρ.comp hs, hρc.comp hsc,
    fun z ↦ ⟨hD (hsa z).1, ?_⟩⟩, fun w ↦ rfl⟩, fun γ' hγ' ↦ ?_⟩
  · have ho := g.preservesOrientationAt_exterior (hout x) L.isClosed_sphereImage
    refine PreservesOrientationAt.of_comp_left ho ?_
      ((g.exterior_localDiffeomorph _ (hout x)).mdifferentiableAt (by simp))
      ((hl₀ x).mdifferentiableAt (by simp))
    rw [hψφ]
    exact h3 x
  · show toSphereThree (F (φ _)) = _
    rw [(hsa z).2, hcur _ (hsa z).1]
    rfl
  · rw [← loopHomologyClass_eq_of_homotopic hhom]
    refine congrArg loopHomologyClass (ContinuousMap.ext fun w ↦ Subtype.ext ?_)
    show (γ' w : M) = (γ₁ w : M)
    rw [hγ', h6]
    exact congrFun hψφ _

end Canon.Link.IsSurgeryGluing

end

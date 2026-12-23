import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleWinding
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.LiftedLink
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.Passage

/-!
# Windings along the components of a link in space

If a function has a logarithm on a link off one of its arcs, it winds only along the component
through the arc, by the excess along the arc up to a sign fixed by the arc.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

/-- Windings of products add. -/
lemma HasLogShift.mul {f g : ℝ → ℂ} {k l : ℤ} (hf : HasLogShift f k) (hg : HasLogShift g l) :
    HasLogShift (fun t => f t * g t) (k + l) := by
  obtain ⟨θ, hθ, eθ, pθ⟩ := hf
  obtain ⟨η, hη, eη, pη⟩ := hg
  exact ⟨fun t => θ t + η t, hθ.add hη, fun t => by rw [Complex.exp_add, eθ, eη],
    fun t => by simp only [pθ, pη]; push_cast; ring⟩

/-- A function with a logarithm on a loop does not wind along it. -/
lemma HasLogShift.eq_zero_of_log {X : Type*} [TopologicalSpace X] {γ : ℝ → X} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) {h Λ : X → ℂ} (hΛ : ContinuousOn Λ (range γ))
    (he : ∀ x ∈ range γ, Complex.exp (Λ x) = h x) {k : ℤ}
    (hk : HasLogShift (fun t => h (γ t)) k) : k = 0 :=
  hk.unique ⟨fun t => Λ (γ t), hΛ.comp_continuous hγ mem_range_self,
    fun t => he _ (mem_range_self t), fun t => by simp [hp t]⟩

/-- A function without zeros has a logarithm on the image of a convex set under an open
embedding. -/
lemma exists_log_image {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
    {φ : V → X} (hφ : Topology.IsOpenEmbedding φ) {C : Set V} (hC : Convex ℝ C)
    (hne : C.Nonempty) {h : X → ℂ} (hh : ContinuousOn h (φ '' C)) (h0 : ∀ x ∈ φ '' C, h x ≠ 0) :
    ∃ Λ : X → ℂ, ContinuousOn Λ (φ '' C) ∧ ∀ x ∈ φ '' C, Complex.exp (Λ x) = h x := by
  classical
  have := hC.contractibleSpace hne
  have := hC.locallyPathConnectedSpace
  obtain ⟨c, hc⟩ := hne
  have hf : Continuous fun q : C => h (φ q) :=
    hh.comp_continuous (hφ.continuous.comp continuous_subtype_val) fun q =>
      mem_image_of_mem φ q.2
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun q => ⟨h (φ q), h0 _ (mem_image_of_mem φ q.2)⟩, hf.subtype_mk _⟩ : C(C, _)) ⟨c, hc⟩
    (Complex.log (h (φ c))) (Subtype.ext (Complex.exp_log (h0 _ (mem_image_of_mem φ hc))))
  let G : V → ℂ := fun q => if hq : q ∈ C then F ⟨q, hq⟩ else 0
  have hG : ContinuousOn G C := continuousOn_iff_continuous_domRestrict.2 <| by
    convert F.continuous with q
    simp [G]
  have : Nonempty V := ⟨c⟩
  have hinv : Function.LeftInverse (Function.invFun φ) φ := Function.leftInverse_invFun hφ.injective
  refine ⟨fun x => G (Function.invFun φ x), hG.comp ?_ ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine (hφ.isInducing.continuousAt_iff.2 ?_).continuousWithinAt
    refine continuousAt_id.congr ?_
    filter_upwards [hφ.isOpen_range.mem_nhds (mem_range_self q)] with x hx
    exact (Function.invFun_eq hx).symm
  · rintro _ ⟨q, hq, rfl⟩
    rwa [hinv q]
  · rintro _ ⟨q, hq, rfl⟩
    show Complex.exp (G (Function.invFun φ (φ q))) = h (φ q)
    rw [hinv q]
    simp only [G, dif_pos hq]
    exact congrArg Subtype.val (congrFun hF ⟨q, hq⟩)

namespace Skein.LinkingForm

open FrameParity

variable (L : FramedLink (𝓡 3) E3)

lemma isSimpleLoop_curve (i : Fin L.numComponents) : IsSimpleLoop (L.curve i) :=
  ⟨(contDiff_curve L i).continuous, L.periodic_curve i,
    fun s t h => (L.isFramedLinkBand.injective i i s t h).2⟩

/-- The component `io` runs through the arc in the direction `ε`: a function with a logarithm off
the arc winds only along it, `ε` times the excess along the arc. -/
def IsArcWinding (α : C(ℝ, E3)) (io : Fin L.numComponents) (ε : ℤˣ) : Prop :=
  ∀ {h Λ : E3 → ℂ} {μ : ℝ → ℂ} {j : ℤ}, ContinuousOn Λ (L.image \ α '' Ioo 0 1) →
    (∀ x ∈ L.image \ α '' Ioo 0 1, Complex.exp (Λ x) = h x) →
    ContinuousOn μ (Icc 0 1) → (∀ u ∈ Icc (0 : ℝ) 1, Complex.exp (μ u) = h (α u)) →
    μ 1 - μ 0 - (Λ (α 1) - Λ (α 0)) = j * (2 * π * Complex.I) →
    ∀ k : Fin L.numComponents → ℤ, (∀ i, HasLogShift (fun t => h (L.curve i t)) (k i)) →
      k = Pi.single io (ε * j)

/-- The winding along each component of a function with a logarithm off an arc of the link. -/
theorem exists_arc_windings (α : C(ℝ, E3)) (hα : InjOn α (Icc 0 1))
    (hsub : α '' Icc 0 1 ⊆ L.image) :
    ∃ (io : Fin L.numComponents) (ε : ℤˣ),
      α '' Icc 0 1 ⊆ range (L.curve io) ∧ IsArcWinding L α io ε := by
  obtain ⟨io, hio⟩ := exists_component L ((nonempty_Icc.2 zero_le_one).image α)
    (isPreconnected_Icc.image α α.continuous.continuousOn) hsub
  obtain ⟨ε, hε⟩ := (isSimpleLoop_curve L io).exists_passage α hα hio
  refine ⟨io, ε, hio, fun {h Λ μ j} hΛ heΛ hμ heμ hexc k hk => funext fun i => ?_⟩
  have hr : range (L.curve i) ⊆ L.image :=
    L.image_eq_iUnion ▸ subset_iUnion (fun i => range (L.curve i)) i
  rcases eq_or_ne i io with rfl | hne
  · have hsub' : range (L.curve i) \ α '' Ioo 0 1 ⊆ L.image \ α '' Ioo 0 1 :=
      sdiff_subset_sdiff_left hr
    rw [Pi.single_eq_same]
    exact hε (hΛ.mono hsub') (fun x hx => heΛ x (hsub' hx)) hμ heμ hexc (hk i)
  · have hsub' : range (L.curve i) ⊆ L.image \ α '' Ioo 0 1 := fun x hx =>
      ⟨hr hx, fun hx' => (L.disjoint_range_curve hne).notMem_of_mem_left hx
        (hio (image_mono Ioo_subset_Icc_self hx'))⟩
    rw [Pi.single_eq_of_ne hne]
    exact (hk i).eq_zero_of_log (contDiff_curve L i).continuous (L.periodic_curve i)
      (hΛ.mono hsub') fun x hx => heΛ x (hsub' hx)

end Skein.LinkingForm

end Canon

end

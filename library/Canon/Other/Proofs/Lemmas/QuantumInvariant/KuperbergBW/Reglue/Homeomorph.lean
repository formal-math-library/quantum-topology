import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MiddleSurface
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs

/-!
# A split space is the manifold of a middle surface with the same curves

If the two cut systems which cut the sides of a split space into balls are, through a
diffeomorphism of the surfaces, the cores of the bands of a middle surface, the space is
homeomorphic to the manifold of that surface so that the sides and the surfaces correspond.

## Main results

* `HeegaardFlow.MiddleSurface.exists_homeomorph_of_cutting`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A space cut into balls on both sides along the images of two systems is the manifold of a
middle surface whose bands have these systems as cores. -/
theorem HeegaardFlow.MiddleSurface.exists_homeomorph_of_cutting {M' : ClosedOrientedManifold 3}
    {H : HeegaardFlow M'} (m : H.MiddleSurface) {g : ℕ} {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [CompactSpace F]
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier) (B : m.SaddleBands) (B' : m.reverse.SaddleBands)
    (e : Fin g ≃ H.zeros 1) (e' : Fin g ≃ H.reverse.zeros 1) {a b : Fin g → Set F}
    (ha : ∀ i, φ '' a i = (B.core (e i)).range) (hb : ∀ i, φ '' b i = (B'.core (e' i)).range)
    {X : Type*} [TopologicalSpace X] [T2Space X] {ι : F → X} (hι : IsEmbedding ι) {U V : Set X}
    (hU : IsClosed U) (hV : IsClosed V) (hUV : U ∪ V = univ) (hr : range ι = U ∩ V)
    (PU : CuttingMap U (U ∩ V) fun i => ι '' a i) (PV : CuttingMap V (U ∩ V) fun i => ι '' b i) :
    ∃ Ψ : M'.carrier ≃ₜ X, (∀ p, Ψ (m.collar (φ p, 0)) = ι p) ∧
      Ψ '' closure m.lowSide = U ∧ Ψ '' m.lowSideᶜ = V := by
  obtain ⟨P⟩ := B.nonempty_cuttingMap e
  obtain ⟨P'⟩ := B'.nonempty_cuttingMap e'
  set j : F → M'.carrier := fun p => m.collar (φ p, 0) with hj
  have hlev : m.collar '' (univ ×ˢ {0}) = range j := by
    rw [prod_singleton, image_image, ← φ.surjective.range_eq, ← range_comp]
    rfl
  have hrev : m.reverse.collar '' (univ ×ˢ {0}) = range j := by
    rw [← hlev, prod_singleton, prod_singleton, image_image, image_image]
    refine congrArg (· '' univ) (funext fun p => ?_)
    exact (m.reverse_collar p 0).trans (by rw [neg_zero])
  have hinter : closure m.lowSide ∩ m.lowSideᶜ = range j := by
    rw [← hlev, ← m.closure_lowSide.1, m.isOpen_lowSide.frontier_eq, sdiff_eq]
  have hhigh : closure m.reverse.lowSide = m.lowSideᶜ := by
    have hd : IsOpen (closure m.lowSide)ᶜ := isClosed_closure.isOpen_compl
    have hsub : (closure m.lowSide)ᶜ ⊆ m.lowSideᶜ := compl_subset_compl.2 subset_closure
    rw [m.lowSide_reverse]
    refine subset_antisymm (closure_minimal hsub m.isOpen_lowSide.isClosed_compl) fun x hx => ?_
    by_cases hxl : x ∈ closure m.lowSide
    · have hx0 : x ∈ m.reverse.collar '' (univ ×ˢ {0}) :=
        hrev ▸ hinter ▸ (⟨hxl, hx⟩ : x ∈ closure m.lowSide ∩ m.lowSideᶜ)
      rw [← m.lowSide_reverse]
      exact frontier_subset_closure (m.reverse.closure_lowSide.1.symm ▸ hx0)
    · exact subset_closure hxl
  rw [hlev, ← hinter] at P
  rw [hhigh, hrev, ← hinter] at P'
  have hca : ∀ i, (fun p => m.collar (p, 0)) '' (B.core (e i)).range = j '' a i := fun i => by
    rw [← ha i, image_image]
  have hcb : ∀ i, (fun p => m.reverse.collar (p, 0)) '' (B'.core (e' i)).range = j '' b i :=
    fun i => by
      rw [← hb i]
      exact (image_image _ φ (b i)).trans
        (image_congr fun p _ => (m.reverse_collar (φ p) 0).trans (by rw [neg_zero]))
  simp only [hca] at P
  simp only [hcb] at P'
  have hjc : Continuous j := m.isLocalDiffeomorph.contMDiff.continuous.comp
    (φ.continuous.prodMk continuous_const)
  have hji : Injective j := fun p q h => φ.injective (congrArg Prod.fst (m.injective h))
  have : Nonempty F := have := m.connectedSpace; Nonempty.map φ.symm inferInstance
  have hje : IsEmbedding j := (hjc.isClosedEmbedding hji).isEmbedding
  have hfj : ∀ p, (ι ∘ invFun j) (j p) = ι p := fun p => congrArg ι (leftInverse_invFun hji p)
  have hf : ContinuousOn (ι ∘ invFun j) (closure m.lowSide ∩ m.lowSideᶜ) := by
    rw [hinter, ← image_univ, hje.isInducing.continuousOn_image_iff]
    exact hι.continuous.continuousOn.congr fun p _ => hfj p
  have hbij : BijOn (ι ∘ invFun j) (closure m.lowSide ∩ m.lowSideᶜ) (U ∩ V) := by
    rw [hinter, ← hr]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨p, (hfj p).symm⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [hfj, hfj] at h
      rw [hι.injective h]
    · rintro _ ⟨p, rfl⟩
      exact ⟨j p, mem_range_self p, hfj p⟩
  have hcl : ∀ s : Set F, (ι ∘ invFun j) '' (j '' s) = ι '' s := fun s => by
    rw [image_image]
    exact image_congr fun p _ => hfj p
  obtain ⟨Ψ, hΨ, hlow, hhigh'⟩ := exists_homeomorph_of_cuttingMap hU hV hUV isClosed_closure
    m.isOpen_lowSide.isClosed_compl
    (eq_univ_of_forall fun x => (em (x ∈ m.lowSide)).imp (fun h => subset_closure h) id) PU PV P P'
    hf hbij (fun i => hcl (a i)) fun i => hcl (b i)
  refine ⟨Ψ, fun p => ?_, hlow, hhigh'⟩
  exact (hΨ (hinter ▸ mem_range_self p)).trans (hfj p)

end Canon

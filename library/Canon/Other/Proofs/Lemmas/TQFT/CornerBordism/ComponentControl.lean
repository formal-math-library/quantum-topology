import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Components
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.EquivalentVia

/-!
# What an equivalence may do to components

An equivalence is determined on components that meet the boundary up to which component it goes
to. On the others it may be replaced by any other diffeomorphism, so an equivalence of bordisms
with corners can be chosen to follow a given map of components.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CornerBordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

/-- A component of the point meets one of the four faces. -/
def MeetsFace (M : CornerBordism W W') (p : M.carrier) : Prop :=
  (∃ w, ConnectedComponents.mk p = ConnectedComponents.mk (M.botCollar (w, 0))) ∨
    (∃ w, ConnectedComponents.mk p = ConnectedComponents.mk (M.topCollar (w, 0))) ∨
    (∃ x, ConnectedComponents.mk p = ConnectedComponents.mk (M.inSide (x, 0))) ∨
    ∃ y, ConnectedComponents.mk p = ConnectedComponents.mk (M.outSide (y, 0))

theorem MeetsFace.congr {M : CornerBordism W W'} {p q : M.carrier} (h : M.MeetsFace p)
    (e : ConnectedComponents.mk q = ConnectedComponents.mk p) : M.MeetsFace q := by
  rcases h with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨x, hx⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨w, e.trans hw⟩
  · exact Or.inr (Or.inl ⟨w, e.trans hw⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, e.trans hx⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨y, e.trans hy⟩))

/-- An equivalence may be changed to one that follows a map of components, given a map that
induces it, agrees with it on the four faces up to components and is an orientation preserving
local diffeomorphism on the components that meet no face. -/
theorem IsEquivalent.isEquivalentVia {M M' : CornerBordism W W'} (h : IsEquivalent M M')
    (j : C(M.carrier, M'.carrier))
    (hb : ∀ w, ConnectedComponents.mk (j (M.botCollar (w, 0))) =
      ConnectedComponents.mk (M'.botCollar (w, 0)))
    (ht : ∀ w, ConnectedComponents.mk (j (M.topCollar (w, 0))) =
      ConnectedComponents.mk (M'.topCollar (w, 0)))
    (hi : ∀ x, ConnectedComponents.mk (j (M.inSide (x, 0))) =
      ConnectedComponents.mk (M'.inSide (x, 0)))
    (ho : ∀ y, ConnectedComponents.mk (j (M.outSide (y, 0))) =
      ConnectedComponents.mk (M'.outSide (y, 0)))
    (hj : Function.Bijective j.continuous.connectedComponentsMap)
    (hloc : ∀ p, ¬ M.MeetsFace p → IsLocalDiffeomorphAt (cornerModel d) (cornerModel d) ∞ j p ∧
      PreservesOrientationAt M.orientation M'.orientation j p)
    (hinj : InjOn j {p | ¬ M.MeetsFace p}) :
    IsEquivalentVia M M' j.continuous.connectedComponentsMap := by
  classical
  obtain ⟨φ, hφ, eb, et, ei, eo⟩ := h
  have hmeet : ∀ p, M.MeetsFace p →
      ConnectedComponents.mk (φ p) = ConnectedComponents.mk (j p) := by
    have key : ∀ p q, ConnectedComponents.mk p = ConnectedComponents.mk q →
        ConnectedComponents.mk (j q) = ConnectedComponents.mk (φ q) →
        ConnectedComponents.mk (φ p) = ConnectedComponents.mk (j p) := fun p q e e' ↦
      (congrArg φ.continuous.connectedComponentsMap e).trans
        (e'.symm.trans (congrArg j.continuous.connectedComponentsMap e.symm))
    rintro p (⟨w, hw⟩ | ⟨w, hw⟩ | ⟨x, hx⟩ | ⟨y, hy⟩)
    · exact key p _ hw ((hb w).trans (congrArg _ (eb w).self_of_nhds.symm))
    · exact key p _ hw ((ht w).trans (congrArg _ (et w).self_of_nhds.symm))
    · exact key p _ hx ((hi x).trans (congrArg _ (ei x).self_of_nhds.symm))
    · exact key p _ hy ((ho y).trans (congrArg _ (eo y).self_of_nhds.symm))
  let ψ : M.carrier → M'.carrier := fun p ↦ if M.MeetsFace p then φ p else j p
  have hψ : ∀ p, ConnectedComponents.mk (ψ p) = ConnectedComponents.mk (j p) := fun p ↦ by
    by_cases hp : M.MeetsFace p
    · simp only [ψ, if_pos hp]; exact hmeet p hp
    · simp only [ψ, if_neg hp]
  have hnear : ∀ p, ∀ᶠ q in 𝓝 p, ConnectedComponents.mk q = ConnectedComponents.mk p := fun p ↦
    ((isOpen_discrete ({ConnectedComponents.mk p} : Set (ConnectedComponents M.carrier))).preimage
      ConnectedComponents.continuous_coe).mem_nhds rfl
  have hS : ∀ p, M.MeetsFace p → ψ =ᶠ[𝓝 p] φ := fun p hp ↦
    (hnear p).mono fun q hq ↦ if_pos (hp.congr hq)
  have hS' : ∀ p, ¬ M.MeetsFace p → ψ =ᶠ[𝓝 p] j := fun p hp ↦
    (hnear p).mono fun q hq ↦ if_neg fun h ↦ hp (h.congr hq.symm)
  have hl : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ ψ := fun p ↦ by
    by_cases hp : M.MeetsFace p
    · exact (φ.isLocalDiffeomorph p).congr_of_eventuallyEq (hS p hp)
    · exact (hloc p hp).1.congr_of_eventuallyEq (hS' p hp)
  have hbij : Function.Bijective ψ := by
    refine ⟨fun p q e ↦ ?_, fun y ↦ ?_⟩
    · have epq : ConnectedComponents.mk p = ConnectedComponents.mk q :=
        hj.1 ((hψ p).symm.trans ((congrArg _ e).trans (hψ q)))
      by_cases hp : M.MeetsFace p
      · simp only [ψ, if_pos hp, if_pos (hp.congr epq.symm)] at e
        exact φ.injective e
      · have hq : ¬ M.MeetsFace q := fun h ↦ hp (h.congr epq)
        simp only [ψ, if_neg hp, if_neg hq] at e
        exact hinj hp hq e
    · obtain ⟨c, hc⟩ := hj.2 (ConnectedComponents.mk y)
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      by_cases hp : M.MeetsFace p
      · have e : ConnectedComponents.mk (φ.symm y) = ConnectedComponents.mk p := by
          have := congrArg φ.symm.continuous.connectedComponentsMap
            ((hmeet p hp).trans hc)
          simpa using this.symm
        exact ⟨φ.symm y, (if_pos (hp.congr e)).trans (φ.apply_symm_apply y)⟩
      · let C : Set M.carrier := connectedComponent p
        have hCn : ∀ q ∈ C, ¬ M.MeetsFace q := fun q hq h ↦
          hp (h.congr (ConnectedComponents.coe_eq_coe'.2 hq).symm)
        have ho' : IsOpen (j '' C) := by
          rw [show j '' C = ψ '' C from image_congr fun q hq ↦ (if_neg (hCn q hq)).symm]
          exact hl.isLocalHomeomorph.isOpenMap _ isOpen_connectedComponent
        have hclopen : IsClopen (j '' C) :=
          ⟨(isClosed_connectedComponent.isCompact.image j.continuous).isClosed, ho'⟩
        have hy : y ∈ connectedComponent (j p) :=
          ConnectedComponents.coe_eq_coe'.1 hc.symm
        obtain ⟨q, hq, rfl⟩ :=
          hclopen.connectedComponent_subset (mem_image_of_mem j mem_connectedComponent) hy
        exact ⟨q, if_neg (hCn q hq)⟩
  refine ⟨hl.diffeomorphOfBijective hbij, fun p ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, fun x ↦ ?_,
    fun y ↦ ?_, hψ⟩
  · show PreservesOrientationAt M.orientation M'.orientation ψ p
    by_cases hp : M.MeetsFace p
    · exact (show PreservesOrientationAt M.orientation M'.orientation φ p from
        hφ p).congr (hS p hp)
    · exact (hloc p hp).2.congr (hS' p hp)
  · filter_upwards [eb w, (M.isOpenEmbedding_botCollar.continuous.tendsto (w, 0)).eventually
      (hS _ (Or.inl ⟨w, rfl⟩))] with q hq hq'
    exact hq'.trans hq
  · filter_upwards [et w, (M.isOpenEmbedding_topCollar.continuous.tendsto (w, 0)).eventually
      (hS _ (Or.inr (Or.inl ⟨w, rfl⟩)))] with q hq hq'
    exact hq'.trans hq
  · filter_upwards [ei x, (M.isOpenEmbedding_inSide.continuous.tendsto (x, 0)).eventually
      (hS _ (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))] with q hq hq'
    exact hq'.trans hq
  · filter_upwards [eo y, (M.isOpenEmbedding_outSide.continuous.tendsto (y, 0)).eventually
      (hS _ (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩))))] with q hq hq'
    exact hq'.trans hq

end Canon.CornerBordism

end

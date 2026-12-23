/-
The back and forth case of the steps between layouts.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.BackForth
import Canon.ThreeDIndex.Invariance.Proofs.Classification.BackForthLayout
import Canon.ThreeDIndex.Invariance.Proofs.Classification.NodeModel
import Canon.ThreeDIndex.Invariance.Proofs.Classification.SameChoice

/-!
# A flip and its inverse on one orbit

When the list of triangulations of a 2-cell in one layout is that of another with a flip and its
inverse inserted, and the layouts agree off the orbit of the cell, a triangulation laid out by
the one is linked to one laid out by the other: their models differ by a 0–2 move.

## Main results

* `SpineCalculus.Filling.IsBackForth.exists_representatives`: representatives after the insertion.
* `SpineCalculus.isIndexLinked_of_isBackForth`, `SpineCalculus.linksBackForth`
-/

noncomputable section

open Equiv Function Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

namespace Filling.IsBackForth

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {ρ : S.Action G}
  {L L' : Layout ι} {F₀ : Finset ι} {p : ℕ}

/-- **Representatives after the insertion**: the old ones and two new ones over the cell. -/
theorem exists_representatives
    (hB : IsBackForth S L L' (fun F => ∃ γ : G, F₀.image (γ • ·) = F) p) (hL' : IsLayout S L')
    (hE' : L'.IsEquivariant ρ) (hF₀ : IsTwoCell S F₀) (Q : L.OrbitData ρ) :
    ∃ (Q' : L'.OrbitData ρ) (e : Q.Tet ⊕ Fin 2 ≃ Q'.Tet),
      (∀ t, Q'.node (e (.inl t)) =
          shiftNode (fun F => ∃ γ : G, F₀.image (γ • ·) = F) p (Q.node t) ∧
        Q'.vertex (e (.inl t)) = Q.vertex t) ∧
      ∀ i, Q'.node (e (.inr i)) = Sum.inr (F₀, p + i.1) := by
  set Φ : Finset ι → Prop := fun F => ∃ γ : G, F₀.image (γ • ·) = F
  have hΦ₀ : Φ F₀ := ⟨1, by simp⟩
  have hΦ : ∀ (g : G) F, Φ (F.image (g • ·)) ↔ Φ F := CellFlips.mem_orbit_image_iff F₀
  have hlen : ∀ i : Fin 2, p + i.1 < L'.len F₀ := fun i => by
    have := hB.le_len F₀ hF₀ hΦ₀
    rw [hB.len_on F₀ hF₀ hΦ₀]
    omega
  choose w hw using fun i : Fin 2 => hL'.exists_isNumbering (u := Sum.inr (F₀, p + i.1))
    ⟨hF₀, hlen i⟩
  let node : Q.Tet ⊕ Fin 2 → Node ι :=
    Sum.elim (fun t => shiftNode Φ p (Q.node t)) fun i => Sum.inr (F₀, p + i.1)
  have hmove : ∀ (γ : G) i, moveNode γ (node (.inr i)) = Sum.inr (F₀.image (γ • ·), p + i.1) :=
    fun γ i => rfl
  have huniq : ∀ u', L'.IsTet S u' →
      ∃! q : G × (Q.Tet ⊕ Fin 2), moveNode q.1 (node q.2) = u' := by
    intro u' hu'
    rcases hB.exists_shift_eq hu' with ⟨u, hu, rfl⟩ | ⟨F, -, ⟨γ, rfl⟩, i, rfl⟩
    · obtain ⟨⟨γ, t⟩, rfl, huniq⟩ := Q.existsUnique_moveNode u hu
      refine ⟨(γ, .inl t), (CellFlips.shiftNode_moveNode hΦ p γ (Q.node t)).symm, ?_⟩
      rintro ⟨δ, s | j⟩ hy
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (huniq (δ, s)
          (shiftNode_injective ((CellFlips.shiftNode_moveNode hΦ p δ (Q.node s)).trans hy)))
        rfl
      · exact absurd ((hmove δ j).symm.trans hy).symm
          (shiftNode_ne (Φ := Φ) ((hΦ δ F₀).2 hΦ₀) (Nat.le_add_right p j.1) (by omega) _)
    · refine ⟨(γ, .inr i), hmove γ i, ?_⟩
      rintro ⟨δ, s | j⟩ hy
      · exact absurd ((CellFlips.shiftNode_moveNode hΦ p δ (Q.node s)).trans hy)
          (shiftNode_ne (Φ := Φ) ((hΦ γ F₀).2 hΦ₀) (Nat.le_add_right p i.1) (by omega) _)
      · obtain ⟨h1, h2⟩ : F₀.image (δ • ·) = F₀.image (γ • ·) ∧ p + j.1 = p + i.1 := by
          simpa [hmove] using (hmove δ j).symm.trans hy
        rw [CellFlips.eq_of_image_eq ρ hF₀ h1, show j = i from Fin.ext (by omega)]
  obtain ⟨Q', e, he⟩ := hE'.exists_orbitData hL' node
    (Sum.rec (fun t => (hB.shift_spec (Q.isTet t)).1) fun i => ⟨hF₀, hlen i⟩) huniq
    (Sum.elim Q.vertex w)
    (Sum.rec (fun t => (hB.shift_spec (Q.isTet t)).2.2 _ (Q.isNumbering t)) hw)
  exact ⟨Q', e, fun t => he (.inl t), fun i => (he (.inr i)).1⟩

end Filling.IsBackForth

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {R : Space → Finset (Fin 4 → CuspSite hS g)}

/-- **Triangulations unfolded before and after a back and forth are linked.** -/
theorem isIndexLinked_of_isBackForth (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hg : S.IsEqualVolumeSystem g) (hR : IsQuadrupleChoice h hk R)
    {L L' : Layout (CuspSite hS g)} (hL : IsChoiceLayout h hk R L)
    (hL' : IsChoiceLayout h hk R L') {F₀ : Finset (CuspSite hS g)}
    (hF₀ : IsTwoCell (cuspSites (hΓ := hS) hk h) F₀) {p : ℕ}
    (hB : IsBackForth (cuspSites (hΓ := hS) hk h) L L'
      (fun F => ∃ γ : S.Γ, F₀.image (γ • ·) = F) p) :
    ∀ T v T₁ v₁ (hT : IsLaidOut h hk R L T v) (hT₁ : IsLaidOut h hk R L' T₁ v₁),
      letI := cuspAction hS
      IsIndexLinked (cuspShift hS h) hT.isRealised.development hT₁.isRealised.development := by
  intro T v T₁ v₁ hT hT₁
  let _ := cuspAction hS
  obtain ⟨Q⟩ := hL.isEquivariant.nonempty_orbitData hL.isLayout
  obtain ⟨Q', ε, hold, hnew⟩ := hB.exists_representatives hL'.isLayout hL'.isEquivariant hF₀ Q
  obtain ⟨U, e, w, hU, H⟩ := exists_unfolding hM hL Q
  obtain ⟨U', e', w', hU', H'⟩ := exists_unfolding hM hL' Q'
  have hl := H.isLaidOut hL hg hR hU
  have hl' := H'.isLaidOut hL' hg hR hU'
  have hD := H.isNodeModel_development hL.isLayout hL.isEquivariant
  have hD' := H'.isNodeModel_development hL'.isLayout hL'.isEquivariant
  obtain ⟨hcusp, heff, -⟩ := properties_of_isSubordinate hS hM (hl.isRealised.isSubordinate hg)
  obtain ⟨hcusp', heff', -⟩ := properties_of_isSubordinate hS hM (hl'.isRealised.isSubordinate hg)
  obtain ⟨mv, hagree⟩ := CellFlips.exists_zeroTwoMove_of_isBackForth hB hL.isLayout hL'.isLayout
    hL.isEquivariant hL'.isEquivariant hF₀ hD hD'
    (fun t => H'.tetEquiv.symm (ε (.inl (H.tetEquiv t))))
    (fun i => H'.tetEquiv.symm (ε (.inr i)))
    (fun t => by rw [Equiv.apply_symm_apply]; exact (hold _).1)
    (fun t => by
      show Q'.vertex (H'.tetEquiv (H'.tetEquiv.symm _)) = _
      rw [Equiv.apply_symm_apply]
      exact (hold _).2)
    (fun i => by rw [Equiv.apply_symm_apply]; exact hnew i) hcusp hcusp'
  have hlink := (H.isIndexLinked_iff H' hl.isRealised hl'.isRealised).2
    (MoveTransport.isIndexLinked_zeroTwo hM
      (fun γ p q hne hp hq => eq_one_of_smul_site_eq hS h hk hne hp hq) hcusp hcusp' heff heff'
      hD.injective hD'.injective hagree (H.isFaithful_development hM hl.isRealised))
  exact ((isIndexLinked_of_isLaidOut_same hM hg hL hT hl).trans hlink).trans
    (isIndexLinked_of_isLaidOut_same hM hg hL' hl' hT₁)

/-- **The back and forth steps link.** -/
theorem linksBackForth (hS : S.IsOriented) (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hg : S.IsEqualVolumeSystem g) (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
    {R : Space → Finset (Fin 4 → CuspSite hS g)} (hR : IsQuadrupleChoice h hk R) :
    LinksBackForth M hS h hk R := by
  intro L L' hL hL' F₀ hF₀ hoff A B p r _ e e' T v T₁ v₁ hT hT₁
  let _ := cuspAction hS
  obtain ⟨L₁, hL₁, htrans, hB⟩ := hL'.exists_isBackForth hL hF₀
    ⟨hoff.1.symm, hoff.2.1.symm, hoff.2.2.1.symm, fun F hF =>
      ⟨(hoff.2.2.2 F hF).1.symm, (hoff.2.2.2 F hF).2.1.symm, (hoff.2.2.2 F hF).2.2.symm⟩⟩ e' e
  exact (isIndexLinked_of_isBackForth hM hg hR hL' hL₁ hF₀ hB T₁ v₁ T v hT₁
    (htrans T v hT)).symm

end SpineCalculus

end

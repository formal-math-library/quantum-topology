/-
Flips under one apex link.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Boundary
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Cases
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Linked
import Canon.ThreeDIndex.Invariance.Proofs.Classification.NodeModel

/-!
# Linking across a flip under one apex

After the 2–3 move on the two simplices under the apex the flat member is the flip inserted next
to the changed cell.  So the developed move of a model of a layout is, up to a renumbering fixed by
the solid tetrahedra, any model of the layout with that flip inserted, and the two are linked.

## Main results

* `SpineCalculus.CellFlips.exists_isIndexLinked_insert`
* `SpineCalculus.exists_isIndexLinked_boundary`: the case of a step of choices.
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.SiteCells
open SpineCalculus.Filling
open scoped Manifold Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {L : Layout ι}
  {tri' : Finset ι → Finset (Finset ι)} {A : Finset ι}

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T : GluedTetrahedra M} {k : ℕ} {X : Type*}
  [AddCommGroup X] [IsAddTorsionFree X] {D : Development T G ι} {node : T.Tet → Node ι}
  {q : Fin 4 → ι} {r : ι}

/-- **A flip under one apex links**: some layout with the changed triangulations has all its
1-efficient models linked to a given 1-efficient model of the layout. -/
theorem exists_isIndexLinked_insert {ρ : S.Action G} (hL : IsLayout S L) (hE : L.IsEquivariant ρ)
    (hstep : IsTriStep (S := S) (G := G) L tri' A)
    (hf : IsTwoTwo S.site A q {r} (L.tri A) (tri' A))
    (hD : IsNodeModel D node (L.IsTet S) L.verts (L.Mate S))
    (hpos : ∀ t, (node t).isLeft → 0 < coneDet (S.site ∘ D.vertex t))
    (hM : Nonempty (Manifold3.BoundaryTori M k))
    (hfree : ∀ (g : G) (p q : ι), p ≠ q → g • p = p → g • q = q → g = 1)
    (hor : T.IsOrientedIdeal) (heff : T.IsOneEfficient) {ξ : Shift G ι X}
    (hfaith : D.IsFaithful ξ) :
    ∃ L' : Layout ι, IsLayout S L' ∧ L'.IsEquivariant ρ ∧ L'.tri = tri' ∧
      ∀ (T' : GluedTetrahedra M) (D' : Development T' G ι) (node' : T'.Tet → Node ι),
        IsNodeModel D' node' (L'.IsTet S) L'.verts (L'.Mate S) →
        (∀ t, (node' t).isLeft → 0 < coneDet (S.site ∘ D'.vertex t)) →
        T'.IsOrientedIdeal → T'.IsOneEfficient → IsIndexLinked ξ D D' := by
  obtain ⟨L', tri₁, hL', hE', htri, hs, -, hψ⟩ :=
    exists_boundaryStep (M := M) hL ρ hE hstep hf
  refine ⟨L', hL', hE', htri, fun T' D' node' hD' hpos' hor' heff' => ?_⟩
  obtain ⟨μ, γ, hμ, hγ, hrel, hflat⟩ := exists_boundary_relation
    (apex_ne (hL.tri_isTriangulation A hstep.cell) hstep.cell hf) hf
  set flat : Node ι := .inl (A, quadSet q) with hflatdef
  obtain ⟨T₁, D₁, node₁, hor₁, hD₁, hpos₁, hlink⟩ :=
    (hs.isValid hL hE).exists_development (A := X) (r := k) ρ hE.det_pos
      (isNodeSystem_layout hL hE) hD hor (fun j => ⟨hs.cell, hs.mem_tri j⟩) (fun _ => rfl)
      hs.card hs.pole_ne hs.notMem hs.mate_old (hs.moveNode_old_ne ρ) (fun u => u.isLeft)
      (fun u => u.isLeft ∧ ∀ g : G, moveNode g flat ≠ u) isLeft_of_moveNode hpos
      (fun _ _ _ h => h.1) rfl hμ
      hrel fun x hx hnew => (hγ x).lt_of_ne fun e => hnew.2 1 (by
        rw [moveNode_one, hflatdef]
        exact congrArg (fun s => Sum.inl (A, s)) (hflat x hx e.symm).symm)
  obtain ⟨ψ, hψmodel, hψinl⟩ := hψ hD₁
  -- the flat member is no simplex of the new layout
  have hnoflat : quadSet q ∉ L'.tri A := fun hq =>
    not_linearIndepOn_quadSet (w := S.site) (q := q) (T := oldPair q) (T' := newPair q)
      ⟨hf.injective, Finset.Subset.rfl, by simp, hf.ratio⟩
      ((hL'.tri_isTriangulation A hs.cell).indep _ hq)
  have hpos₁' : ∀ t, ((ψ ∘ node₁) t).isLeft → 0 < coneDet (S.site ∘ D₁.vertex t) := by
    intro t ht
    obtain ⟨x, hx⟩ := Sum.isLeft_iff.1 ht
    have e : ψ (node₁ t) = node₁ t := hψinl _ x hx
    refine hpos₁ t ⟨by simpa only [comp_apply, e] using ht, fun g he => hnoflat ?_⟩
    have hok := hψmodel.ok_node t
    rw [comp_apply, e, ← he] at hok
    have hmem : (quadSet q).image (g • ·) ∈ L'.tri (A.image (g • ·)) := hok.2
    rw [hE'.tri g A hs.cell] at hmem
    exact (Finset.image_injective (MulAction.injective g)).mem_finset_image.1 hmem
  obtain ⟨heff₁, hmatch⟩ := isOneEfficient_and_isIndexLinked_of_isNodeModel (ζ := ξ) hM hfree
    (isNodeSystem_layout hL' hE') hψmodel hD' hor₁ hor' heff' (fun u => u.isLeft) isLeft_of_moveNode
    (fun v => 0 < coneDet (S.site ∘ v)) (fun _ σ => sign_eq_one_of_coneDet_pos σ)
    (fun g _ => coneDet_smul_pos ρ hE.det_pos g) hpos₁' hpos'
    fun u hu => exists_reach_solid hL' hu
  obtain ⟨hlink₁, hf₁⟩ := hlink ξ hM hfree heff heff₁ hfaith
  exact hlink₁.trans (hmatch hf₁)

end SpineCalculus.CellFlips

namespace SpineCalculus

open Hyperbolic.CompleteStructure SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint

attribute [local instance 2000] decEqPoint

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} (hS : S.IsOriented) {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r)) (hg : S.IsEqualVolumeSystem g)
  (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

include hM hg

/-- **A flip of a quadrilateral under one apex in one orbit of cells is realised by linked
triangulations.** -/
theorem exists_isIndexLinked_boundary
    (R R' : Space → Finset (Fin 4 → CuspSite hS g)) (hR : IsQuadrupleChoice h hk R)
    (hR' : IsQuadrupleChoice h hk R') (A : Finset (CuspSite hS g))
    (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A) (q : Fin 4 → CuspSite hS g)
    (x : CuspSite hS g)
    (hf : CellFlips.IsTwoTwo (cuspSites (hΓ := hS) hk h).site A q {x}
      ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)
      ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t))
    (hoff : ∀ y, IsVertex (cuspSites (hΓ := hS) hk h) y →
      (∀ γ : S.Γ, (cuspSiteAction (hΓ := hS) hk h).rep γ
        (Filling.centre (cuspSites (hΓ := hS) hk h) A) ≠ y) → R' y = R y) :
    ∃ (T : GluedTetrahedra M) (v : _) (T₁ : GluedTetrahedra M) (v₁ : _)
      (hT : IsRealised h hk R T v) (hT₁ : IsRealised h hk R' T₁ v₁),
      letI := cuspAction hS
      IsIndexLinked (cuspShift hS h) hT.development hT₁.development := by
  obtain ⟨L, hL⟩ := hR.exists_isChoiceLayout
  obtain ⟨Q⟩ := hL.isEquivariant.nonempty_orbitData hL.isLayout
  obtain ⟨T, e, v, hor, H⟩ := exists_unfolding hM hL Q
  have hT := (H.isLaidOut hL hg hR hor).isRealised
  obtain ⟨-, heff, -⟩ := properties_of_isSubordinate hS hM (hT.isSubordinate hg)
  have hpos : ∀ t, (Q.node (H.tetEquiv t)).isLeft →
      0 < coneDet ((cuspSites (hΓ := hS) hk h).site ∘ H.development.vertex t) := fun t ht => by
    obtain ⟨⟨B, s⟩, hs⟩ := Sum.isLeft_iff.1 ht
    exact H.coneDet_development hs
  obtain ⟨L', hlay, hequiv, htri, hlink⟩ := CellFlips.exists_isIndexLinked_insert hL.isLayout
    hL.isEquivariant (hL.isTriStep hR' hA hoff) (q := q) (r := x) (by rwa [hL.tri_eq A hA])
    (H.isNodeModel_development hL.isLayout hL.isEquivariant) hpos hM
    (fun δ p q hpq => eq_one_of_smul_site_eq hS h hk hpq) hor heff (H.isFaithful_development hM hT)
  have hL' : IsChoiceLayout h hk R' L' := ⟨hlay, hequiv, fun B _ => by rw [htri]⟩
  obtain ⟨Q'⟩ := hequiv.nonempty_orbitData hlay
  obtain ⟨T₁, e₁, v₁, hor₁, H₁⟩ := exists_unfolding hM hL' Q'
  have hT₁ := (H₁.isLaidOut hL' hg hR' hor₁).isRealised
  obtain ⟨-, heff₁, -⟩ := properties_of_isSubordinate hS hM (hT₁.isSubordinate hg)
  refine ⟨T, v, T₁, v₁, hT, hT₁, (H.isIndexLinked_iff H₁ hT hT₁).2
    (hlink T₁ H₁.development _ (H₁.isNodeModel_development hlay hequiv) (fun t ht => ?_)
      hor₁ heff₁)⟩
  obtain ⟨⟨B, s⟩, hs⟩ := Sum.isLeft_iff.1 ht
  exact H₁.coneDet_development hs

end SpineCalculus

end

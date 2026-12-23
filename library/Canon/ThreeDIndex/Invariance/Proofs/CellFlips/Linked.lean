/-
Models of two layouts that differ by a substitution in one orbit of cells are linked.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Develop
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.SolidStep

/-!
# Linking across a substitution in a cell

Let two equivariant layouts have the same flips and differ by two simplices replaced by three in
one orbit of cells.  The developed 2–3 move of a development modelled on the first is modelled on
the second, so it is a renumbering of any other development modelled on the second, the numbers of
the solid tetrahedra fixing the orientations.  Hence 1-efficient models of the two layouts are
linked.

## Main results

* `SpineCalculus.CellFlips.exists_reach_solid`: every tetrahedron of a layout reaches a solid one.
* `SpineCalculus.CellFlips.IsSolidStep.mate_old`: the two old simplices are mates.
* `SpineCalculus.CellFlips.IsSolidStep.isIndexLinked`
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.SiteCells
open SpineCalculus.Filling
open scoped Manifold Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {L : Layout ι}

/-- Every tetrahedron of a layout is connected by mates to a solid one. -/
theorem exists_reach_solid (hL : IsLayout S L) {u : Node ι} (hu : L.IsTet S u) :
    ∃ w : Node ι, w.isLeft ∧ Relation.ReflTransGen
      (fun a b => ∃ t, t ⊆ L.verts a ∧ t.card = 3 ∧ L.Mate S a b t) u w := by
  rcases u with x | ⟨F, j⟩
  · exact ⟨_, rfl, .refl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨hF, hj⟩ := hu
    have ht : ({L.flip F j 0, L.flip F j 1, L.flip F j 2} : Finset ι) ∈ oldPair (L.flip F j) := by
      simp [oldPair]
    obtain ⟨c, hc, -⟩ := hL.carrier_spec hF hj.le ((hL.isFlip F hF j hj).old_subset ht)
    have hglue : L.Glued S c (.inr (F, j)) {L.flip F j 0, L.flip F j 1, L.flip F j 2} :=
      .lay hF hj ht hc
    obtain ⟨-, -, hsub, h3⟩ := hL.glued_spec hglue
    rw [Layout.IsCarrier.eq_def] at hc
    cases ho : owner (L.flip F) j {L.flip F j 0, L.flip F j 1, L.flip F j 2} with
    | none =>
      rw [ho] at hc
      obtain ⟨s, -, -, rfl⟩ := hc
      exact ⟨_, rfl, .single ⟨_, hsub, h3, Or.inr hglue⟩⟩
    | some i =>
      rw [ho] at hc
      subst hc
      obtain ⟨w, hw, hpath⟩ := ih i (owner_lt ho).1 ⟨hF, (owner_lt ho).1.trans hj⟩
      exact ⟨w, hw, .head ⟨_, hsub, h3, Or.inr hglue⟩ hpath⟩

variable {tri' : Finset ι → Finset (Finset ι)} {A c : Finset ι} {p : Fin 2 → ι}

/-- The two simplices of a substitution in a cell are no translates of each other. -/
theorem IsSolidStep.moveNode_old_ne (ρ : S.Action G) (hs : IsSolidStep G S L tri' A p c) (g : G) :
    moveNode g ((solidSubstitution A p c).old 0) ≠ (solidSubstitution A p c).old 1 := fun he => by
  simp only [solidSubstitution, moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq,
    Prod.mk.injEq] at he
  obtain rfl := eq_of_cell_image_eq ρ hs.cell (he.1.trans (by simp) : _ = A.image ((1 : G) • ·))
  simp only [one_smul, Finset.image_id'] at he
  exact hs.pole_ne ((Finset.mem_insert.1 (he.2 ▸ Finset.mem_insert_self (p 0) c)).resolve_right
    (hs.notMem 0))

/-- The two simplices of a substitution in a cell are mates on their common triangle. -/
theorem IsSolidStep.mate_old (hs : IsSolidStep G S L tri' A p c) :
    L.Mate S ((solidSubstitution A p c).old 0) ((solidSubstitution A p c).old 1) c := by
  refine .inl (.inner hs.cell (hs.mem_tri 0) (hs.mem_tri 1) (fun e => ?_) ?_ hs.card)
  · exact hs.pole_ne ((Finset.mem_insert.1 (e ▸ Finset.mem_insert_self (p 0) c)).resolve_right
      (hs.notMem 0))
  · rw [Finset.insert_inter_of_notMem (by simp [hs.pole_ne, hs.notMem]),
      Finset.inter_insert_of_notMem (hs.notMem 1), Finset.inter_self]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T T' : GluedTetrahedra M} {r : ℕ} {X : Type*}
  [AddCommGroup X] [IsAddTorsionFree X] {D : Development T G ι} {D' : Development T' G ι}
  {node : T.Tet → Node ι} {node' : T'.Tet → Node ι}

/-- **Models of layouts across a substitution in a cell are linked.** -/
theorem IsSolidStep.isIndexLinked {ρ : S.Action G} (hs : IsSolidStep G S L tri' A p c)
    (hL : IsLayout S L) (hE : L.IsEquivariant ρ)
    (hL' : IsLayout S { L with tri := tri' })
    (hE' : ({ L with tri := tri' } : Layout ι).IsEquivariant ρ)
    {μ : Fin 2 → ℝ} {γ : ι → ℝ} (hμ : ∀ j, 0 < μ j)
    (hrel : ∑ j, μ j • S.site (p j) = ∑ x ∈ c, γ x • S.site x) (hγ : ∀ x ∈ c, 0 < γ x)
    (hD : IsNodeModel D node (L.IsTet S) L.verts (L.Mate S))
    (hpos : ∀ t, (node t).isLeft → 0 < coneDet (S.site ∘ D.vertex t))
    (hD' : IsNodeModel D' node' (({ L with tri := tri' } : Layout ι).IsTet S)
      ({ L with tri := tri' } : Layout ι).verts (({ L with tri := tri' } : Layout ι).Mate S))
    (hpos' : ∀ t, (node' t).isLeft → 0 < coneDet (S.site ∘ D'.vertex t))
    (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hfree : ∀ (g : G) (p q : ι), p ≠ q → g • p = p → g • q = q → g = 1)
    (hor : T.IsOrientedIdeal) (hor' : T'.IsOrientedIdeal)
    (heff : T.IsOneEfficient) (heff' : T'.IsOneEfficient) {ξ : Shift G ι X}
    (hf : D.IsFaithful ξ) : IsIndexLinked ξ D D' := by
  set σ := solidSubstitution A p c with hσ
  have hold : ∀ j, L.IsTet S (σ.old j) := fun j => ⟨hs.cell, hs.mem_tri j⟩
  have hdet := hE.det_pos
  obtain ⟨T₁, D₁, node₁, hor₁, hD₁, hpos₁, hlink⟩ :=
    (hs.isValid hL hE).exists_development (A := X) (r := r) ρ hdet (isNodeSystem_layout hL hE) hD
      hor hold (fun _ => rfl) hs.card hs.pole_ne hs.notMem hs.mate_old (hs.moveNode_old_ne ρ)
      (fun u => u.isLeft) (fun u => u.isLeft) isLeft_of_moveNode hpos (fun _ _ _ h => h) rfl hμ hrel
      fun x hx _ => hγ x hx
  obtain ⟨heff₁, hmatch⟩ := isOneEfficient_and_isIndexLinked_of_isNodeModel (ζ := ξ) hM hfree
    (isNodeSystem_layout hL' hE') hD₁ hD' hor₁ hor' heff' (fun u => u.isLeft) isLeft_of_moveNode
    (fun v => 0 < coneDet (S.site ∘ v)) (fun _ σ => sign_eq_one_of_coneDet_pos σ)
    (fun g _ => coneDet_smul_pos ρ hdet g) hpos₁ hpos' fun u hu => exists_reach_solid hL' hu
  obtain ⟨hlink₁, hf₁⟩ := hlink ξ hM hfree heff heff₁ hf
  exact hlink₁.trans (hmatch hf₁)

end SpineCalculus.CellFlips

end

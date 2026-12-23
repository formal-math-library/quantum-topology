/-
Equivariant layouts and the moved tetrahedra.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Position

/-!
# Equivariant layouts

When a group moves the sites by symmetries of the cone and a layout is equivariant, the group
moves its tetrahedra, their gluings and the positions of their points along.

## Main definitions

* `SpineCalculus.Filling.Layout.IsEquivariant`: equivariant layouts.
* `SpineCalculus.Filling.moveNode`: the moved tetrahedron.

## Main results

* `SpineCalculus.Filling.Layout.IsEquivariant.mate`: gluings move along.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells SpineCalculus.EpsteinPenner
open Finsupp (linearCombination)

namespace SpineCalculus.Filling

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι]

/-- The moved tetrahedron. -/
def moveNode (g : G) : Node ι → Node ι :=
  Sum.map (Prod.map (Finset.image (g • ·)) (Finset.image (g • ·)))
    (Prod.map (Finset.image (g • ·)) id)

/-- The layout commutes with the group. -/
structure Layout.IsEquivariant (L : Layout ι) {S : Sites ι} (ρ : S.Action G) : Prop where
  tri : ∀ (g : G) A, IsCellSet S A →
    L.tri (A.image (g • ·)) = (L.tri A).image (Finset.image (g • ·))
  twoCell : ∀ (g : G) F, IsTwoCell S F →
    L.below (F.image (g • ·)) = (L.below F).image (g • ·) ∧
      L.above (F.image (g • ·)) = (L.above F).image (g • ·) ∧
      L.len (F.image (g • ·)) = L.len F ∧
      (∀ j i, L.flip (F.image (g • ·)) j i = g • L.flip F j i) ∧
      ∀ j, L.stage (F.image (g • ·)) j = (L.stage F j).image (Finset.image (g • ·))
  det_pos : ∀ g : G, 0 < LinearMap.det (ρ.rep g)

/-- Moving twice is moving by the product. -/
theorem moveNode_mul (g g' : G) (u : Node ι) : moveNode (g * g') u = moveNode g (moveNode g' u) :=
    by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩ <;>
    simp [moveNode, Finset.image_image, Function.comp_def, mul_smul]

/-- Moving by the identity fixes. -/
theorem moveNode_one (u : Node ι) : moveNode (1 : G) u = u := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩ <;> simp [moveNode]

variable {S : Sites ι} (ρ : S.Action G)

include ρ

/-- A moved cell is a cell, with the moved vector. -/
theorem isCellSet_image {A : Finset ι} (hA : IsCellSet S A) (g : G) :
    IsCellSet S (A.image (g • ·)) ∧ centre S (A.image (g • ·)) = ρ.rep g (centre S A) := by
  obtain ⟨hv, hc⟩ := hA.centre_spec
  have hA' : IsCellSet S (A.image (g • ·)) :=
    ⟨_, isVertex_rep ρ g hv, by rw [contact_rep, hc, Finset.coe_image, Set.image_smul]⟩
  refine ⟨hA', (hA'.eq_centre fun a ha => ?_).symm⟩
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [ρ.value_rep]
  exact hA.value_centre hb

/-- A moved two-dimensional cell is one. -/
theorem isTwoCell_image {F : Finset ι} (hF : IsTwoCell S F) (g : G) :
    IsTwoCell S (F.image (g • ·)) := by
  obtain ⟨A, B, hA, hB, hne, rfl, h3⟩ := hF
  exact ⟨_, _, (isCellSet_image ρ hA g).1, (isCellSet_image ρ hB g).1,
    fun e => hne (Finset.image_injective (MulAction.injective g) e),
    (Finset.image_inter _ _ (MulAction.injective g)).symm,
    by rwa [Finset.card_image_of_injective _ (MulAction.injective g)]⟩

variable {ρ} {L : Layout ι}

namespace Layout.IsEquivariant

variable (hE : L.IsEquivariant ρ)

include hE

/-- Moved tetrahedra are tetrahedra, with the moved vertices. -/
theorem isTet {u : Node ι} (hu : L.IsTet S u) (g : G) :
    L.IsTet S (moveNode g u) ∧ L.verts (moveNode g u) = (L.verts u).image (g • ·) := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · exact ⟨⟨(isCellSet_image ρ hu.1 g).1, hE.tri g A hu.1 ▸ Finset.mem_image_of_mem _ hu.2⟩, rfl⟩
  · obtain ⟨-, -, h3, h4, -⟩ := hE.twoCell g F hu.1
    refine ⟨⟨isTwoCell_image ρ hu.1 g, h3 ▸ hu.2⟩, ?_⟩
    show quadSet (L.flip (F.image (g • ·)) j) = (quadSet (L.flip F j)).image (g • ·)
    rw [funext (h4 j)]
    simp [quadSet, Finset.image_image, Function.comp_def]

/-- The owners of exposed triangles move along. -/
theorem owner_image {F : Finset ι} (hF : IsTwoCell S F) (g : G) (k : ℕ) (t : Finset ι) :
    owner (L.flip (F.image (g • ·))) k (t.image (g • ·)) = owner (L.flip F) k t := by
  obtain ⟨-, -, -, h4, -⟩ := hE.twoCell g F hF
  induction k with
  | zero => rfl
  | succ k ih =>
    have : t.image (g • ·) ∈ newPair (L.flip (F.image (g • ·)) k) ↔ t ∈ newPair (L.flip F k) := by
      have e : newPair (L.flip (F.image (g • ·)) k) =
          (newPair (L.flip F k)).image (Finset.image (g • ·)) := by
        rw [funext (h4 k)]
        simp [newPair, Finset.image_insert]
      rw [e]
      exact (Finset.image_injective (MulAction.injective g)).mem_finset_image
    simp only [owner, this, ih]

/-- Gluings move along as soon as the sides of two-dimensional cells are cells. -/
theorem mate_of_cells
    (hcells : ∀ F, IsTwoCell S F → IsCellSet S (L.below F) ∧ IsCellSet S (L.above F))
    {u u' : Node ι} {t : Finset ι} (h : L.Mate S u u' t) (g : G) :
    L.Mate S (moveNode g u) (moveNode g u') (t.image (g • ·)) := by
  have carrier : ∀ {F k t u}, IsTwoCell S F → IsCellSet S (L.below F) → L.IsCarrier F k t u →
      L.IsCarrier (F.image (g • ·)) k (t.image (g • ·)) (moveNode g u) := by
    intro F k t u hF hb hu
    obtain ⟨h1, -, -, -, -⟩ := hE.twoCell g F hF
    rw [Layout.IsCarrier.eq_def, hE.owner_image hF] at *
    cases ho : owner (L.flip F) k t with
    | none =>
      rw [ho] at hu
      obtain ⟨s, hs, hts, rfl⟩ := hu
      exact ⟨s.image (g • ·), h1 ▸ hE.tri g _ hb ▸ Finset.mem_image_of_mem _ hs,
        Finset.image_subset_image hts, by simp [moveNode, h1]⟩
    | some j =>
      rw [ho] at hu
      obtain rfl := hu
      rfl
  have glued : ∀ {u u' t}, L.Glued S u u' t →
      (∀ F, IsTwoCell S F → IsCellSet S (L.below F) ∧ IsCellSet S (L.above F)) →
      L.Glued S (moveNode g u) (moveNode g u') (t.image (g • ·)) := by
    intro u u' t h hcells
    cases h with
    | @inner A s s' _ hA hs hs' hne hi h3 =>
      exact .inner (isCellSet_image ρ hA g).1 (hE.tri g A hA ▸ Finset.mem_image_of_mem _ hs)
        (hE.tri g A hA ▸ Finset.mem_image_of_mem _ hs')
        (fun e => hne (Finset.image_injective (MulAction.injective g) e))
        (by rw [← Finset.image_inter _ _ (MulAction.injective g), hi])
        (by rwa [Finset.card_image_of_injective _ (MulAction.injective g)])
    | @lay F _ k _ hF hk ht hu =>
      obtain ⟨-, -, h3, h4, -⟩ := hE.twoCell g F hF
      refine .lay (isTwoCell_image ρ hF g) (h3 ▸ hk) ?_ (carrier hF (hcells F hF).1 hu)
      show t.image (g • ·) ∈ oldPair (L.flip (F.image (g • ·)) k)
      rw [funext (h4 k)]
      have e : oldPair (fun i => g • L.flip F k i) =
          (oldPair (L.flip F k)).image (Finset.image (g • ·)) := by
        simp [oldPair, Finset.image_insert]
      exact e ▸ Finset.mem_image_of_mem _ ht
    | @cap F _ s _ hF ht hu hs hts =>
      obtain ⟨-, h2, h3, -, h5⟩ := hE.twoCell g F hF
      have := Layout.Glued.cap (L := L) (S := S) (isTwoCell_image ρ hF g)
        (by rw [h3, h5]; exact Finset.mem_image_of_mem _ ht)
        (by rw [h3]; exact carrier hF (hcells F hF).1 hu)
        (s := s.image (g • ·)) (by rw [h2, hE.tri g _ (hcells F hF).2]
                                   exact Finset.mem_image_of_mem _ hs)
        (Finset.image_subset_image hts)
      rwa [h2] at this
  exact h.imp (fun h => glued h hcells) fun h => glued h hcells

/-- **Gluings move along.** -/
theorem mate (hL : IsLayout S L) {u u' : Node ι} {t : Finset ι} (h : L.Mate S u u' t) (g : G) :
    L.Mate S (moveNode g u) (moveNode g u') (t.image (g • ·)) :=
  hE.mate_of_cells (fun F hF => ⟨(hL.cells F hF).1, (hL.cells F hF).2.1⟩) h g

end Layout.IsEquivariant

end SpineCalculus.Filling

/-
Cylinders and external collars of piecewise-linear manifolds.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Collar
import Canon.Lemmas.StatementNotions.PLCollar.Height
import Canon.StatementNotions.OneBall
import Canon.StatementNotions.PLManifold

/-!
# Cylinders and collars

The cylinder on a compact piecewise-linear manifold `Y`, and a manifold `M` with the cylinder on a
part `Y` of its boundary attached to it.  Both are subsets of a space with one more coordinate, the
height, which is the first one.

## Main definitions

* `PLBlob.Manifold.cylinder Y J`: the cylinder `Y × J` on `Y`.
* `PLBlob.BoundaryPart M Y`: embeddings of `Y` as a part of the boundary of `M`.
* `PLBlob.BoundaryPart.collar p J m hm`: the manifold `M × {m} ∪ Y × J`, where `m` is an end of `J`.
-/

open CategoryTheory Set Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ}

namespace Manifold

variable (Y : Manifold k)

/-- The boundary of a manifold of any dimension; it is empty in dimension `0`. -/
def bdry : Manifold (k - 1) where
  ambientDim := Y.ambientDim
  carrier := Subtype.val '' Y.rim
  isCompact := by
    cases k with
    | zero => simp [rim]
    | succ k => exact (isCompact_range Y.isPL_incl.continuous).image continuous_subtype_val
  isLocallyCube x hx := by
    cases k with
    | zero => simp [rim] at hx
    | succ k => exact isLocallyCube_image Y.isPL_incl Y.incl_injective hx

/-- The inclusion of the boundary. -/
def bdryIncl : Y.bdry → Y := inclusion (Subtype.coe_image_subset _ _)

variable (J : OneBall)

/-- The **cylinder** `Y × J`; the points of `J` are the first coordinates. -/
def cylinder : Manifold (k + 1) where
  ambientDim := Y.ambientDim + 1
  carrier := {q | q 0 ∈ J.carrier ∧ Fin.tail q ∈ Y.carrier}
  isCompact := isCompact_prodSet isCompact_Icc Y.isCompact
  isLocallyCube _ hq := isLocallyCube_prodSet J.2 hq (Y.isLocallyCube _ hq.2)

/-- The height of a point of the cylinder. -/
def cylinderHeight (q : Y.cylinder J) : J.carrier := ⟨q.1 (0 : Fin (Y.ambientDim + 1)), q.2.1⟩

/-- The projection of the cylinder. -/
def cylinderProj (q : Y.cylinder J) : Y := ⟨Fin.tail q.1, q.2.2⟩

/-- The first end of the cylinder. -/
def cylinderStart (y : Y) : Y.cylinder J := ⟨Fin.cons J.1.fst y.1, left_mem_Icc.2 J.2.le, y.2⟩

/-- The second end of the cylinder. -/
def cylinderEnd (y : Y) : Y.cylinder J := ⟨Fin.cons J.1.snd y.1, right_mem_Icc.2 J.2.le, y.2⟩

/-- The cylinder on the boundary, in the cylinder. -/
def cylinderSide : Y.bdry.cylinder J → Y.cylinder J :=
  inclusion fun _ hq => ⟨hq.1, Subtype.coe_image_subset _ _ hq.2⟩

variable {J} in
/-- The inclusion of a cylinder in a longer one. -/
def cylinderIncl {J' : OneBall} (h : J.carrier ⊆ J'.carrier) : Y.cylinder J → Y.cylinder J' :=
  inclusion fun _ hq => ⟨h hq.1, hq.2⟩

end Manifold

/-- A manifold `Y` embedded as a **part of the boundary** of `M`: a submanifold of codimension zero
of the boundary, the closure of whose complement is a submanifold too.  The last condition always
holds, by Newman's theorem on balls in spheres.

See more: morrison-walker-blob-complex p.16 ; morrison-walker-blob-complex p.98 -/
structure BoundaryPart (M : Manifold (k + 1)) (Y : Manifold k) where
  incl : Y → M.boundary
  isPL_incl : IsPL incl
  incl_injective : Function.Injective incl
  exists_rest : ∃ (R : Manifold k) (r : R → M.boundary), IsPL r ∧ Function.Injective r ∧
    range r = closure (range incl)ᶜ

namespace BoundaryPart

variable {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)

theorem isLocallyCube_rest {x : Fin M.boundary.ambientDim → ℝ}
    (hx : x ∈ Subtype.val '' closure (range p.incl)ᶜ) :
    IsLocallyCube k (Subtype.val '' closure (range p.incl)ᶜ) x := by
  obtain ⟨R, r, hr, hr', h⟩ := p.exists_rest
  rw [← h] at hx ⊢
  exact isLocallyCube_image hr hr' hx

/-- The **rest of the boundary**: the closure of the complement of `Y`. -/
def rest : Manifold k where
  ambientDim := M.boundary.ambientDim
  carrier := Subtype.val '' closure (range p.incl)ᶜ
  isCompact := isClosed_closure.isCompact.image continuous_subtype_val
  isLocallyCube _ hx := p.isLocallyCube_rest hx

/-- The inclusion of the rest of the boundary. -/
def restIncl : p.rest → M.boundary := inclusion (Subtype.coe_image_subset _ _)

theorem isPL_restIncl : IsPL p.restIncl := isPL_inclusion (Subtype.coe_image_subset _ _)

theorem restIncl_injective : Function.Injective p.restIncl :=
  inclusion_injective (Subtype.coe_image_subset _ _)

theorem range_restIncl : range p.restIncl = closure (range p.incl)ᶜ :=
  (range_inclusion (Subtype.coe_image_subset _ _)).trans
    (Set.ext fun _ => Subtype.val_injective.mem_set_image)

/-- The image of a manifold in the boundary of `M`. -/
theorem image_eq_range {X : Manifold k} (i : X → M.boundary) :
    Subtype.val '' range i = range fun y => (M.incl (i y)).1 :=
  (range_comp _ _).symm

/-- The part `Y` of the boundary, as a set. -/
def partSet : Set (Fin M.ambientDim → ℝ) := range fun y => (M.incl (p.incl y)).1

theorem isLocallyCube_collar {J : OneBall} {m : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd)
    {q : Fin (M.ambientDim + 1) → ℝ}
    (hq : q ∈ prodSet {m} M.carrier ∪ prodSet J.carrier p.partSet) :
    IsLocallyCube (k + 1) (prodSet {m} M.carrier ∪ prodSet J.carrier p.partSet) q ∧
      (q ∈ boundarySet (k + 1) (prodSet {m} M.carrier ∪ prodSet J.carrier p.partSet) ↔
        q 0 = m ∧ Fin.tail q ∈ (range fun y => (M.incl (p.restIncl y)).1) ∨
          q 0 = J.1.fst + J.1.snd - m ∧ Fin.tail q ∈ p.partSet ∨
            q 0 ∈ J.carrier ∧ Fin.tail q ∈ rimSet k p.partSet) := by
  have hcl : IsClosedEmbedding (Subtype.val : M.boundary → Fin M.ambientDim → ℝ) :=
    M.boundary.isCompact.isClosed.isClosedEmbedding_subtypeVal
  have hJ : J.carrier = uIcc m (J.1.fst + J.1.snd - m) := by
    rcases hm with rfl | rfl
    · rw [add_sub_cancel_left, uIcc_of_le J.2.le]
    · rw [add_sub_cancel_right, uIcc_of_ge J.2.le]
  rw [partSet, hJ, ← image_eq_range] at hq ⊢
  rw [← image_eq_range]
  refine PLTopology.isLocallyCube_collar M.isLocallyCube M.isCompact
    (Subtype.coe_image_subset _ _) ?_ (fun _ => isLocallyCube_image p.isPL_incl p.incl_injective)
    (fun _ => isLocallyCube_image p.isPL_restIncl p.restIncl_injective) ?_ hq
  · exact ((isCompact_range p.isPL_incl.continuous).image continuous_subtype_val).isClosed
  · rw [p.range_restIncl, ← hcl.closure_image_eq,
      image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
    rfl

/-- The manifold `M × {m} ∪ Y × J`, where `m` is an end of `J`: the manifold `M` with an **external
collar** on `Y`.

See more: morrison-walker-blob-complex p.16 ; morrison-walker-blob-complex p.98 -/
def collar (J : OneBall) (m : ℝ) (hm : m = J.1.fst ∨ m = J.1.snd) : Manifold (k + 1) where
  ambientDim := M.ambientDim + 1
  carrier := {q | q 0 = m ∧ Fin.tail q ∈ M.carrier} ∪
    {q | q 0 ∈ J.carrier ∧ Fin.tail q ∈ p.partSet}
  isCompact := (isCompact_prodSet isCompact_singleton M.isCompact).union
    (isCompact_prodSet isCompact_Icc (isCompact_range (continuous_subtype_val.comp
      (M.isPL_incl.comp p.isPL_incl).continuous)))
  isLocallyCube _ hq := (p.isLocallyCube_collar hm hq).1

variable (J : OneBall) {m : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd)

/-- The rest of the boundary of `M`, in `M` with a collar. -/
def collarRest (y : p.rest) : p.collar J m hm :=
  ⟨Fin.cons m (M.incl (p.restIncl y)).1, .inl ⟨rfl, (M.incl (p.restIncl y)).2⟩⟩

/-- The cylinder on `Y`, in `M` with a collar. -/
def collarCylinder (q : Y.cylinder J) : p.collar J m hm :=
  ⟨Fin.cons (Y.cylinderHeight J q).1 (M.incl (p.incl (Y.cylinderProj J q))).1,
    .inr ⟨q.2.1, _, rfl⟩⟩

variable {J} {hm} in
/-- The inclusion of a manifold with a collar in one with a longer collar. -/
def collarIncl {J' : OneBall} {hm' : m = J'.1.fst ∨ m = J'.1.snd} (h : J.carrier ⊆ J'.carrier) :
    p.collar J m hm → p.collar J' m hm' :=
  inclusion (union_subset_union_right _ fun _ hq => ⟨h hq.1, hq.2⟩)

end BoundaryPart

namespace OneBall

variable {a b c : ℝ} (hab : a < b) (hbc : b < c)

theorem subset_left : (mk hab).carrier ⊆ (mk (hab.trans hbc)).carrier :=
  Icc_subset_Icc_right hbc.le

theorem subset_right : (mk hbc).carrier ⊆ (mk (hab.trans hbc)).carrier :=
  Icc_subset_Icc_left hab.le

end OneBall

section Homeo

variable {J J' : OneBall} (f : J ⟶ J')

/-- The homeomorphism of cylinders given by a homeomorphism of intervals. -/
def Manifold.cylinderHomeo (Y : Manifold k) : (Y.cylinder J).Homeo (Y.cylinder J') :=
  (heightHomeo Y.ambientDim f.1).restrict (fun _ hq => hq.1) (fun _ hq => hq.1)
    fun q => and_congr_left' (iff_of_true q.2 (heightHomeo Y.ambientDim f.1 q).2)

theorem BoundaryPart.height_mem {M : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
    {m : ℝ} {hm : m = J.1.fst ∨ m = J.1.snd} {q : Fin (M.ambientDim + 1) → ℝ}
    (hq : q ∈ (p.collar J m hm).carrier) : q 0 ∈ J.carrier := by
  rcases hq with ⟨h, -⟩ | h
  · rcases hm with rfl | rfl
    exacts [h.symm ▸ left_mem_Icc.2 J.2.le, h.symm ▸ right_mem_Icc.2 J.2.le]
  · exact h.1

/-- The homeomorphism of manifolds with collars given by a homeomorphism of intervals; it moves `M`
from the height `m` to the height `m'`. -/
def BoundaryPart.collarHomeo {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)
    {m m' : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd) (hm' : m' = J'.1.fst ∨ m' = J'.1.snd)
    (h : ∀ r, r.1 = m ↔ (f.1 r).1 = m') : (p.collar J m hm).Homeo (p.collar J' m' hm') :=
  (heightHomeo M.ambientDim f.1).restrict (fun _ => height_mem) (fun _ => height_mem)
    fun q => or_congr (and_congr_left' (h ⟨q.1 0, q.2⟩))
      (and_congr_left' (iff_of_true q.2 (heightHomeo M.ambientDim f.1 q).2))

end Homeo

end PLBlob

end

import Canon.Other.Proofs.Lemmas.Manifold.Descent
import Canon.Other.Proofs.TQFT.UnorientedBordism

/-!
# Folded cylinders

A free involution of a closed manifold, combined with the reversal of the interval, is a free
involution of the cylinder on it. The quotient is a bordism from the empty manifold to the
manifold: for the half turn of the circle the Möbius band, for the exchange of two copies a bent
cylinder.

## Main definitions

* `ClosedManifold.FreeInvolution X`;
* `ClosedManifold.FreeInvolution.foldBordism`.

## Main results

* `ClosedManifold.FreeInvolution.fold_eq_fold_iff`;
* `ClosedManifold.FreeInvolution.isLocalDiffeomorph_fold`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.ClosedManifold

open Canon.Manifold

variable {d : ℕ} {X : ClosedManifold d}

/-- A free smooth involution of a closed manifold. -/
structure FreeInvolution (X : ClosedManifold d) where
  /-- The involution. -/
  toDiffeomorph : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier
  apply_apply : ∀ x, toDiffeomorph (toDiffeomorph x) = x
  apply_ne : ∀ x, toDiffeomorph x ≠ x

namespace FreeInvolution

variable (ν : X.FreeInvolution)

/-- The involution of the cylinder: the given one, with the interval reversed. -/
def turn : (X.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮collarModel d, collarModel d⟯
    (X.carrier × Icc (0 : ℝ) 1) :=
  ν.toDiffeomorph.prodCongr intervalFlip

theorem turn_turn (a : X.carrier × Icc (0 : ℝ) 1) : ν.turn (ν.turn a) = a :=
  Prod.ext (ν.apply_apply _) (intervalFlip_intervalFlip _)

theorem turn_ne (a : X.carrier × Icc (0 : ℝ) 1) : ν.turn a ≠ a := fun h ↦
  ν.apply_ne a.1 (congrArg Prod.fst h)

/-- Points of the cylinder exchanged by the involution are identified. -/
def foldSetoid : Setoid (X.carrier × Icc (0 : ℝ) 1) where
  r a b := b = a ∨ b = ν.turn a
  iseqv := {
    refl := fun _ ↦ .inl rfl
    symm := fun {a b} h ↦ h.elim (fun e ↦ .inl e.symm) fun e ↦ .inr (by rw [e, ν.turn_turn])
    trans := fun {a b c} hab hbc ↦ by
      rcases hab with rfl | rfl <;> rcases hbc with rfl | rfl
      exacts [.inl rfl, .inr rfl, .inr rfl, .inl (ν.turn_turn a)] }

/-- The folded cylinder. -/
def Space : Type := Quotient ν.foldSetoid

instance : TopologicalSpace ν.Space := inferInstanceAs (TopologicalSpace (Quotient ν.foldSetoid))

instance : CompactSpace ν.Space := inferInstanceAs (CompactSpace (Quotient ν.foldSetoid))

/-- The projection of the cylinder. -/
def fold (a : X.carrier × Icc (0 : ℝ) 1) : ν.Space := Quotient.mk ν.foldSetoid a

theorem surjective_fold : Surjective ν.fold := Quotient.mk_surjective

theorem continuous_fold : Continuous ν.fold := continuous_quotient_mk'

theorem fold_eq_fold_iff {a b : X.carrier × Icc (0 : ℝ) 1} :
    ν.fold a = ν.fold b ↔ b = a ∨ b = ν.turn a :=
  Quotient.eq

theorem fold_turn (a : X.carrier × Icc (0 : ℝ) 1) : ν.fold (ν.turn a) = ν.fold a :=
  (ν.fold_eq_fold_iff.2 (.inr rfl)).symm

theorem isOpenMap_fold : IsOpenMap ν.fold := fun U hU ↦ by
  have h : ν.fold ⁻¹' (ν.fold '' U) = U ∪ ν.turn ⁻¹' U := by
    ext a
    constructor
    · rintro ⟨b, hb, hab⟩
      rcases ν.fold_eq_fold_iff.1 hab with rfl | rfl
      exacts [.inl hb, .inr (show ν.turn (ν.turn b) ∈ U by rwa [ν.turn_turn])]
    · rintro (ha | ha)
      exacts [⟨a, ha, rfl⟩, ⟨ν.turn a, ha, ν.fold_turn a⟩]
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1
    (show IsOpen (ν.fold ⁻¹' (ν.fold '' U)) from h ▸ hU.union (hU.preimage ν.turn.continuous))

/-- Near a point the projection is injective. -/
theorem isLocalHomeomorph_fold : IsLocalHomeomorph ν.fold := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a ↦ ?_
  obtain ⟨U, V, hU, hV, haU, haV, hUV⟩ := t2_separation (ν.turn_ne a).symm
  have hW : IsOpen (U ∩ ν.turn ⁻¹' V) := hU.inter (hV.preimage ν.turn.continuous)
  refine ⟨U ∩ ν.turn ⁻¹' V, hW.mem_nhds ⟨haU, haV⟩, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (ν.continuous_fold.comp continuous_subtype_val) ?_
    (ν.isOpenMap_fold.comp hW.isOpenMap_subtype_val)
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  rcases ν.fold_eq_fold_iff.1 h with e | e
  · exact Subtype.ext e.symm
  · exact absurd (e ▸ hy.1 : ν.turn x ∈ U) fun hxU ↦ disjoint_left.1 hUV hxU hx.2

instance : T2Space ν.Space := by
  refine ⟨fun p q hpq ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ν.surjective_fold p
  obtain ⟨b, rfl⟩ := ν.surjective_fold q
  obtain ⟨U₁, V₁, hU₁, hV₁, ha₁, hb₁, h₁⟩ := t2_separation (show a ≠ b from
    fun h ↦ hpq (congrArg ν.fold h))
  obtain ⟨U₂, V₂, hU₂, hV₂, ha₂, hb₂, h₂⟩ := t2_separation (show a ≠ ν.turn b from
    fun h ↦ hpq (h ▸ ν.fold_turn b))
  refine ⟨ν.fold '' (U₁ ∩ U₂), ν.fold '' (V₁ ∩ ν.turn ⁻¹' V₂),
    ν.isOpenMap_fold _ (hU₁.inter hU₂),
    ν.isOpenMap_fold _ (hV₁.inter (hV₂.preimage ν.turn.continuous)),
    mem_image_of_mem _ ⟨ha₁, ha₂⟩, mem_image_of_mem _ ⟨hb₁, hb₂⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  rcases ν.fold_eq_fold_iff.1 hxy with rfl | rfl
  · exact disjoint_left.1 h₁ hx.1 hy.1
  · exact disjoint_left.1 h₂ hx.2 hy.2

theorem hasSmoothLifts_fold : HasSmoothLifts (collarModel d) ∞ ν.fold := fun u v h ↦ by
  rcases ν.fold_eq_fold_iff.1 h with rfl | rfl
  · exact ⟨id, contMDiffAt_id, rfl, .rfl⟩
  · exact ⟨ν.turn, ν.turn.contMDiff.contMDiffAt, rfl, Eventually.of_forall ν.fold_turn⟩

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) ν.Space :=
  ν.isLocalHomeomorph_fold.chartedSpace ν.surjective_fold

instance : IsManifold (collarModel d) ∞ ν.Space :=
  ν.hasSmoothLifts_fold.isManifold ν.isLocalHomeomorph_fold ν.surjective_fold

theorem isLocalDiffeomorph_fold :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ ν.fold :=
  ν.hasSmoothLifts_fold.isLocalDiffeomorph ν.isLocalHomeomorph_fold ν.surjective_fold

/-- The collar of the folded cylinder. -/
def collar (p : X.Collar) : ν.Space := ν.fold (cylinderCollarBot X.carrier p)

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ ν.collar := fun p ↦
  (isLocalDiffeomorph_cylinderCollarBot p).comp _ _ (ν.isLocalDiffeomorph_fold _)

theorem injective_collar : Injective ν.collar := fun p q h ↦ by
  rcases ν.fold_eq_fold_iff.1 h with e | e
  · exact (isOpenEmbedding_cylinderCollarBot.injective e).symm
  · exfalso
    have hp : (intervalCollar p.2 : ℝ) < 1 / 2 := collarProfile_lt_half _
    have hq : (intervalCollar q.2 : ℝ) < 1 / 2 := collarProfile_lt_half _
    have he : (intervalCollar q.2 : ℝ) = 1 - (intervalCollar p.2 : ℝ) :=
      (congrArg (fun a : X.carrier × Icc (0 : ℝ) 1 ↦ (a.2 : ℝ)) e).trans (coe_intervalFlip_apply _)
    linarith

theorem collar_zero (x : X.carrier) :
    ν.collar (x, 0) = ν.fold (x, ⟨0, by norm_num⟩) := by
  rw [collar, cylinderCollarBot_zero]

/-- The folded cylinder, as a bordism from the empty manifold. -/
def foldBordism : UnorientedBordism (ClosedManifold.empty d) X where
  carrier := ν.Space
  inCollar p := isEmptyElim p.1
  outCollar := ν.collar
  isOpenEmbedding_inCollar :=
    IsLocalDiffeomorph.isOpenEmbedding (I₁ := collarModel d) (I₂ := collarModel d) (n := ∞)
      (fun p : (ClosedManifold.empty d).Collar ↦ isEmptyElim p.1)
      fun p ↦ isEmptyElim p.1
  isOpenEmbedding_outCollar := ν.isLocalDiffeomorph_collar.isOpenEmbedding ν.injective_collar
  isLocalDiffeomorph_inCollar p := isEmptyElim p.1
  isLocalDiffeomorph_outCollar := ν.isLocalDiffeomorph_collar
  disjoint_collars := disjoint_left.2 fun _ ⟨p, _⟩ ↦ isEmptyElim p.1
  boundary_eq := by
    have hb : (collarModel d).boundary (X.carrier × Icc (0 : ℝ) 1) = _ :=
      boundary_cylinder
    ext q
    obtain ⟨a, rfl⟩ := ν.surjective_fold q
    have hq : a ∈ (collarModel d).boundary (X.carrier × Icc (0 : ℝ) 1) ↔
        ν.fold a ∈ (collarModel d).boundary ν.Space :=
      (ν.isLocalDiffeomorph_fold a).isBoundaryPoint_iff (by simp)
    rw [← hq, hb]
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · exact .inr ⟨(x, 0), rfl, congrArg ν.fold hx⟩
      · refine .inr ⟨(ν.toDiffeomorph x, 0), rfl, ?_⟩
        rw [← hx, ← ν.fold_turn (cylinderCollarTop X.carrier (x, 0))]
        refine congrArg ν.fold (Prod.ext rfl ?_)
        exact (intervalFlip_intervalFlip _).symm
    · rintro (⟨p, -, -⟩ | ⟨⟨x, t⟩, ht, hx⟩)
      · exact isEmptyElim p.1
      · obtain rfl : t = 0 := ht
        rcases ν.fold_eq_fold_iff.1 hx with rfl | rfl
        · exact .inl ⟨x, rfl⟩
        · refine .inr ⟨ν.toDiffeomorph x, ?_⟩
          rfl

end FreeInvolution

end Canon.ClosedManifold

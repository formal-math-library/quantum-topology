import Canon.Other.Proofs.TQFT.Extended.Diffeomorphism
import Canon.Other.Proofs.TQFT.Extended.OneBordism
import Canon.Other.Proofs.TQFT.Extended.Transport

/-!
# Two-dimensional bordisms between Moore bordisms

A 2-bordism between Moore bordisms `M`, `N` from `X` to `Y` is a signed surface in `ℝ × (ℝ × ℓ²)`,
with coordinates `(s, t, u)`, which is the cylinder on `M` for very negative `s`, that on `N` for
very positive `s`, the double cylinder on `X` for `t` below some positive number and that on `Y`
for very large `t`. Two of them are equivalent if they are diffeomorphic by a map which is the
identity outside a box in the `(s, t)`-plane; a 2-morphism is a class of this relation.

## Main definitions

* `TwoBordism M N`: 2-bordisms from `M` to `N`, with `TwoBordism.id`.
* `TwoBordism.IsEquivalent`: diffeomorphism relative to the outside of a box.
* `TwoCell M N`: the classes.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε]

/-- The ambient space of 2-bordisms, with coordinates height `s`, time `t` and position. -/
abbrev SurfaceAmbient : Type := ℝ × (ℝ × BordismAmbient)

/-- The height and time of a point. -/
def heightTime (q : SurfaceAmbient) : ℝ × ℝ := (q.1, q.2.1)

theorem continuous_heightTime : Continuous heightTime :=
  continuous_fst.prodMk (continuous_fst.comp continuous_snd)

/-- The double cylinder on an object: the plane times its points. -/
def BordismPoints.sheet (X : BordismPoints ε) : SignedSubmanifold ε 2 SurfaceAmbient :=
  X.toSubmanifold.cylinder.cylinder

/-- A 2-bordism from `M` to `N`: a signed surface in `ℝ × (ℝ × ℓ²)` that is compact over compact
parts of the plane and agrees with the cylinder on `M` below some height, with that on `N` above
some height, with the double cylinder on `X` before some positive time and with that on `Y` after
some time.



-/
@[ext]
structure TwoBordism {X Y : BordismPoints ε} (M N : MooreBordism X Y) where
  /-- The signed surface, prolonged by cylinders. -/
  toSubmanifold : SignedSubmanifold ε 2 SurfaceAmbient
  isCompact_inter : ∀ K : Set (ℝ × ℝ), IsCompact K →
    IsCompact (toSubmanifold.carrier ∩ heightTime ⁻¹' K)
  exists_bottom : ∃ a, SignedSubmanifold.AgreeOn (Iio a ×ˢ univ) toSubmanifold
    M.toSubmanifold.cylinder
  exists_top : ∃ b, SignedSubmanifold.AgreeOn (Ioi b ×ˢ univ) toSubmanifold
    N.toSubmanifold.cylinder
  exists_left : ∃ δ > 0, SignedSubmanifold.AgreeOn (univ ×ˢ (Iio δ ×ˢ univ)) toSubmanifold X.sheet
  exists_right : ∃ R, SignedSubmanifold.AgreeOn (univ ×ˢ (Ioi R ×ˢ univ)) toSubmanifold Y.sheet

variable {X Y : BordismPoints ε} {M N : MooreBordism X Y}

/-- A Moore bordism is compact over compact intervals of time. -/
theorem MooreBordism.isCompact_inter (M : MooreBordism X Y) (a b : ℝ) :
    IsCompact (M.toSubmanifold.carrier ∩ Icc a b ×ˢ univ) := by
  have hL := M.length_nonneg
  have heq : M.toSubmanifold.carrier ∩ Icc a b ×ˢ univ =
      ((Icc a b ∩ Iic 0) ×ˢ X.toSubmanifold.carrier) ∪
        ((M.toSubmanifold.carrier ∩ Icc 0 M.length ×ˢ univ) ∩ Icc a b ×ˢ univ) ∪
          ((Icc a b ∩ Ici M.length) ×ˢ Y.toSubmanifold.carrier) := by
    ext q
    constructor
    · rintro ⟨hq, hab, -⟩
      rcases le_or_gt q.1 0 with h0 | h0
      · exact Or.inl (Or.inl ⟨⟨hab, h0⟩, (((M.mem_iff_of_neg h0).1).1 hq).2⟩)
      rcases le_or_gt M.length q.1 with h1 | h1
      · exact Or.inr ⟨⟨hab, h1⟩, (((M.mem_iff_of_length_le h1).1).1 hq).2⟩
      · exact Or.inl (Or.inr ⟨⟨hq, ⟨h0.le, h1.le⟩, trivial⟩, hab, trivial⟩)
    · rintro ((⟨⟨hab, h0⟩, hX⟩ | ⟨⟨hq, -⟩, hab⟩) | ⟨⟨hab, h1⟩, hY⟩)
      · exact ⟨(M.mem_iff_of_neg h0).1.2 ⟨trivial, hX⟩, hab, trivial⟩
      · exact ⟨hq, hab⟩
      · exact ⟨(M.mem_iff_of_length_le h1).1.2 ⟨trivial, hY⟩, hab, trivial⟩
  rw [heq]
  exact (((isCompact_Icc.inter_right isClosed_Iic).prod X.isCompact).union
    (M.isCompact_slab.inter_right (isClosed_Icc.prod isClosed_univ))).union
      ((isCompact_Icc.inter_right isClosed_Ici).prod Y.isCompact)

/-- The cylinder on a Moore bordism is compact over compact parts of the plane. -/
theorem MooreBordism.isCompact_cylinder_inter (M : MooreBordism X Y) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    IsCompact (M.toSubmanifold.cylinder.carrier ∩ heightTime ⁻¹' K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hsub : M.toSubmanifold.cylinder.carrier ∩ heightTime ⁻¹' K =
      (Icc (-R) R ×ˢ (M.toSubmanifold.carrier ∩ Icc (-R) R ×ˢ univ)) ∩ heightTime ⁻¹' K := by
    ext q
    refine ⟨fun ⟨hq, hqK⟩ => ⟨?_, hqK⟩, fun ⟨⟨_, hq, _⟩, hqK⟩ => ⟨⟨trivial, hq⟩, hqK⟩⟩
    have := hR hqK
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le] at this
    exact ⟨⟨this.1.1, this.1.2⟩, hq.2, ⟨this.2.1, this.2.2⟩, trivial⟩
  rw [hsub]
  exact (isCompact_Icc.prod (M.isCompact_inter _ _)).inter_right
    (hK.isClosed.preimage continuous_heightTime)

namespace TwoBordism

/-- The identity 2-bordism: the cylinder. -/
protected def id (M : MooreBordism X Y) : TwoBordism M M where
  toSubmanifold := M.toSubmanifold.cylinder
  isCompact_inter _ hK := M.isCompact_cylinder_inter hK
  exists_bottom := ⟨0, .refl _ _⟩
  exists_top := ⟨0, .refl _ _⟩
  exists_left := by
    obtain ⟨δ, hδ, h, -⟩ := M.exists_collar
    exact ⟨δ, hδ, h.cylinder (isOpen_Iio.prod isOpen_univ)⟩
  exists_right := by
    obtain ⟨δ, hδ, -, h⟩ := M.exists_collar
    exact ⟨M.length - δ, h.cylinder (isOpen_Ioi.prod isOpen_univ)⟩

/-- The points outside the box `[-R, R] × [-R, R]` of the plane. -/
def exterior (R : ℝ) : Set SurfaceAmbient := {q | R < |q.1| ∨ R < |q.2.1|}

theorem exterior_anti {R R' : ℝ} (h : R ≤ R') : exterior R' ⊆ exterior R :=
  fun _ hq => hq.imp h.trans_lt h.trans_lt

/-- Two 2-bordisms are equivalent if they are diffeomorphic relative to the outside of some box of
the plane; for `ε = ℤˣ` the diffeomorphism preserves orientations.

-/
def IsEquivalent (S T : TwoBordism M N) : Prop :=
  ∃ R, SignedSubmanifold.IsDiffeomorphicRel (exterior R) S.toSubmanifold T.toSubmanifold

theorem isEquivalent_equivalence : Equivalence (IsEquivalent (M := M) (N := N)) where
  refl _ := ⟨0, .refl _ _⟩
  symm := fun ⟨R, h⟩ => ⟨R, h.symm⟩
  trans := fun ⟨R, h⟩ ⟨R', h'⟩ => ⟨max R R', (h.mono (exterior_anti (le_max_left _ _))).trans
    (h'.mono (exterior_anti (le_max_right _ _)))⟩

/-- Equivalence of 2-bordisms, as a setoid. -/
def setoid (M N : MooreBordism X Y) : Setoid (TwoBordism M N) :=
  ⟨IsEquivalent, isEquivalent_equivalence⟩

end TwoBordism

/-- A 2-morphism of the bordism bicategory: a class of 2-bordisms under diffeomorphism relative
to the boundary.

-/
def TwoCell (M N : MooreBordism X Y) : Type _ :=
  Quotient (TwoBordism.setoid M N)

/-- The class of a 2-bordism. -/
def TwoCell.mk {M N : MooreBordism X Y} (S : TwoBordism M N) : TwoCell M N :=
  Quotient.mk (TwoBordism.setoid M N) S

theorem TwoCell.mk_eq_mk_iff {S T : TwoBordism M N} :
    TwoCell.mk S = TwoCell.mk T ↔ S.IsEquivalent T :=
  Quotient.eq (r := TwoBordism.setoid M N)

theorem TwoCell.exists_rep (x : TwoCell M N) : ∃ S, TwoCell.mk S = x :=
  Quotient.exists_rep x

end Canon

import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Parts
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SignedGlue
import Canon.Other.Proofs.TQFT.Extended.HorizontalComp

/-!
# Composites along the empty object are disjoint unions of bordisms

The curve of a composite of closed Moore bordisms is the sum of the two curves, and the class of a
horizontal composite of 2-cells between them is the sum of the two classes, in bordisms without
orientation for any signs and in oriented bordisms for signs in `ℤˣ`.

## Main definitions

* `MooreBordism.compIso`, `MooreBordism.unorientedCompIso`: the sum of the objects is the object
  of the composite.

## Main results

* `TwoCell.toBord_hcomp`, `TwoCell.toUnorientedBord_hcomp`.
* `TwoCell.toBord_hcomp_id_left`.
-/

open Set Filter Topology Function CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold

namespace MooreBordism

section

variable {ε : Type} [InvolutiveNeg ε]
  (M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty)

theorem exists_curveCompDiffeomorph :
    ∃ e : (M.curve.disjointUnion N.curve).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M.comp N).curve.carrier,
      (∀ x, (M.comp N).toSubmanifold.incl (e (.inl x)) = M.toSubmanifold.incl x) ∧
      ∀ x, (M.comp N).toSubmanifold.incl (e (.inr x)) =
        (lineTranslation BordismAmbient M.length).toFun (N.toSubmanifold.incl x) := by
  obtain ⟨δ, hδ, hl, hr⟩ := M.comp_agreeOn_left N
  refine exists_diffeomorph_parts (τ := id) (isSignedMap_id _) (isSignedMap_map _ (subset_univ _))
    (O := Iio M.length ×ˢ univ) (O' := Ioi M.length ×ˢ univ) (isOpen_Iio.prod isOpen_univ)
    (isOpen_Ioi.prod isOpen_univ) (hl.symm.mono ?_) (hr.symm.mono ?_)
    (fun q hq ↦ ⟨(M.time_mem_Ioo hq).2, trivial⟩)
    (fun q hq ↦ ⟨show M.length < q.1 + M.length by linarith [(N.time_mem_Ioo hq).1], trivial⟩)
    injective_id (fun p q h ↦ ?_) (fun p hp q hq h ↦ ?_) ?_
  · exact prod_mono (Iio_subset_Iio (by linarith)) subset_rfl
  · exact prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl
  · exact Prod.ext (add_right_cancel (congrArg Prod.fst h) :) (congrArg Prod.snd h :)
  · have h' : p.1 = q.1 + M.length := congrArg Prod.fst h
    linarith [(M.time_mem_Ioo hp).2, (N.time_mem_Ioo hq).1]
  · rintro q (⟨-, hq⟩ | ⟨-, hq⟩)
    · exact .inl ⟨q, hq, rfl⟩
    · exact .inr ⟨(q.1 - M.length, q.2), hq, Prod.ext (sub_add_cancel q.1 M.length) rfl⟩

/-- The sum of the curves is the curve of the composite. -/
def compDiffeomorph :
    (M.curve.disjointUnion N.curve).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M.comp N).curve.carrier :=
  (M.exists_curveCompDiffeomorph N).choose

theorem incl_compDiffeomorph_inl (x : M.toSubmanifold.Space) :
    (M.comp N).toSubmanifold.incl (M.compDiffeomorph N (.inl x)) = M.toSubmanifold.incl x :=
  (M.exists_curveCompDiffeomorph N).choose_spec.1 x

theorem incl_compDiffeomorph_inr (x : N.toSubmanifold.Space) :
    (M.comp N).toSubmanifold.incl (M.compDiffeomorph N (.inr x)) =
      (lineTranslation BordismAmbient M.length).toFun (N.toSubmanifold.incl x) :=
  (M.exists_curveCompDiffeomorph N).choose_spec.2 x

/-- The sum of the objects of two closed Moore bordisms in bordisms without orientation is the
object of their composite. -/
def unorientedCompIso :
    ({ manifold := M.curve.disjointUnion N.curve } : UnorientedBord 1) ≅
      (M.comp N).toUnorientedObj :=
  UnorientedBord.isoOfDiffeomorph (M.compDiffeomorph N)

end

variable (M N : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty)

theorem isOrientationPreserving_compDiffeomorph :
    IsOrientationPreserving (M.closedManifold.disjointUnion N.closedManifold).orientation
      (M.comp N).closedManifold.orientation (M.compDiffeomorph N) := by
  obtain ⟨δ, hδ, hl, hr⟩ := M.comp_agreeOn_left N
  obtain ⟨e, he, hel, her⟩ := exists_partsDiffeomorph (M₁ := M.comp N) (τ := id) (isSignedMap_id _)
    (isSignedMap_map (lineTranslation BordismAmbient M.length) (subset_univ _))
    (O := Iio M.length ×ˢ univ) (O' := Ioi M.length ×ˢ univ) (isOpen_Iio.prod isOpen_univ)
    (isOpen_Ioi.prod isOpen_univ)
    (hl.symm.mono (prod_mono (Iio_subset_Iio (by linarith)) subset_rfl))
    (hr.symm.mono (prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl))
    (fun q hq ↦ ⟨(M.time_mem_Ioo hq).2, trivial⟩)
    (fun q hq ↦ ⟨show M.length < q.1 + M.length by linarith [(N.time_mem_Ioo hq).1], trivial⟩)
    injective_id
    (fun p q h ↦ Prod.ext (add_right_cancel (congrArg Prod.fst h) :) (congrArg Prod.snd h :))
    (fun p hp q hq h ↦ by
      have h' : p.1 = q.1 + M.length := congrArg Prod.fst h
      linarith [(M.time_mem_Ioo hp).2, (N.time_mem_Ioo hq).1])
    (fun q h ↦ by
      rcases h with ⟨-, hq⟩ | ⟨-, hq⟩
      · exact .inl ⟨q, hq, rfl⟩
      · exact .inr ⟨(q.1 - M.length, q.2), hq, Prod.ext (sub_add_cancel q.1 M.length) rfl⟩)
  have h : M.compDiffeomorph N = e := Diffeomorph.ext fun z ↦ by
    refine (M.comp N).toSubmanifold.incl_injective ?_
    rcases z with x | x
    · exact (M.incl_compDiffeomorph_inl N x).trans (hel x).symm
    · exact (M.incl_compDiffeomorph_inr N x).trans (her x).symm
  exact h ▸ he

/-- The sum of the objects of two closed Moore bordisms is the object of their composite. -/
def compIso :
    ({ manifold := M.closedManifold.disjointUnion N.closedManifold } : Bord 1) ≅
      (M.comp N).toObj :=
  Bord.isoOfDiffeomorph (M.compDiffeomorph N) (M.isOrientationPreserving_compDiffeomorph N)

end MooreBordism

namespace TwoBordism

variable {ε : Type} [InvolutiveNeg ε]
  {M M' N N' : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}

/-- The map `(s, t, u) ↦ (s, t + ℓ s, u)`. -/
def shearMap (ℓ : ℝ → ℝ) (q : SurfaceAmbient) : SurfaceAmbient := (q.1, (q.2.1 + ℓ q.1, q.2.2))

theorem isSignedMap_shearMap (T : TwoBordism N N') {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) :
    IsSignedMap (shearMap ℓ) T.toSubmanifold (T.toSubmanifold.shear ℓ hℓ) :=
  (isSignedMap_map _ (subset_univ _)).congr fun _ _ ↦ rfl

theorem injective_shearMap (ℓ : ℝ → ℝ) : Injective (shearMap ℓ) := fun p q h ↦ by
  have h1 : p.1 = q.1 := (congrArg Prod.fst h :)
  have h2 : p.2.1 + ℓ p.1 = q.2.1 + ℓ q.1 := (congrArg (fun r : SurfaceAmbient ↦ r.2.1) h :)
  rw [h1] at h2
  exact Prod.ext h1 (Prod.ext (add_right_cancel h2) (congrArg (fun r : SurfaceAmbient ↦ r.2.2) h :))

/-- A 2-bordism between closed Moore bordisms has positive times. -/
theorem time_pos (T : TwoBordism N N') {q : SurfaceAmbient} (hq : q ∈ T.toSubmanifold.carrier) :
    0 < q.2.1 := by
  obtain ⟨δ, hδ, h⟩ := T.exists_left
  exact lt_of_not_ge fun h' ↦ ((h q ⟨trivial, h'.trans_lt hδ, trivial⟩).1.1 hq).2.2

variable {S : TwoBordism M M'} {T : TwoBordism N N'} {U : TwoBordism (M.comp N) (M'.comp N')}
  {ℓ : ℝ → ℝ} {η : ℝ}

/-- Left of the profile there is nothing of the sheared factor, right of it nothing of the first. -/
theorem time_lt_of_agreeOn
    (hS : AgreeOn (rightOfCurve fun s ↦ ℓ s - η) S.toSubmanifold
      (BordismPoints.empty (ε := ε)).sheet) (hη : 0 < η) {q : SurfaceAmbient}
    (hq : q ∈ S.toSubmanifold.carrier) : q.2.1 < ℓ q.1 :=
  lt_of_not_ge fun h ↦ ((hS q (show ℓ q.1 - η < q.2.1 by linarith)).1.1 hq).2.2

/-- A horizontal composite is covered by the first factor and the sheared second one. -/
theorem subset_union_shearMap {hℓ : ContDiff ℝ ∞ ℓ} (hη : 0 < η)
    (hU₁ : AgreeOn (leftOfCurve fun s ↦ ℓ s + η) U.toSubmanifold S.toSubmanifold)
    (hU₂ : AgreeOn (rightOfCurve fun s ↦ ℓ s - η) U.toSubmanifold (T.toSubmanifold.shear ℓ hℓ)) :
    U.toSubmanifold.carrier ⊆
      id '' S.toSubmanifold.carrier ∪ shearMap ℓ '' T.toSubmanifold.carrier := by
  intro q hq
  rcases lt_or_ge q.2.1 (ℓ q.1) with h | h
  · exact .inl ⟨q, (hU₁ q (show q.2.1 < ℓ q.1 + η by linarith)).1.1 hq, rfl⟩
  · refine .inr ⟨(q.1, (q.2.1 - ℓ q.1, q.2.2)), (mem_shear _ hℓ q).1
      ((hU₂ q (show ℓ q.1 - η < q.2.1 by linarith)).1.1 hq), ?_⟩
    exact Prod.ext rfl (Prod.ext (sub_add_cancel q.2.1 (ℓ q.1)) rfl)

/-- Three 2-bordisms are straight on one interval, outside of which a profile is constant. -/
theorem exists_isStraight_profile (S : TwoBordism M M') (T : TwoBordism N N')
    (U : TwoBordism (M.comp N) (M'.comp N')) (hℓ : IsProfile M M' ℓ) :
    ∃ a b, S.IsStraight a b ∧ T.IsStraight a b ∧ U.IsStraight a b ∧
      (∀ s < a + 1, ℓ s = M.length) ∧ ∀ s, b - 1 < s → ℓ s = M'.length := by
  obtain ⟨K, hKl, hKr⟩ := hℓ.eventually_eq
  obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ := S.exists_isStraight (|K| + 1)
  obtain ⟨a₂, b₂, -, -, h₂⟩ := T.exists_isStraight 0
  obtain ⟨a₃, b₃, -, -, h₃⟩ := U.exists_isStraight 0
  refine ⟨min (min a₁ a₂) a₃, max (max b₁ b₂) b₃,
    h₁.mono ((min_le_left _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_left _ _)),
    h₂.mono ((min_le_left _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_left _ _)),
    h₃.mono (min_le_right _ _) (le_max_right _ _), fun s hs ↦ hKl s ?_, fun s hs ↦ hKr s ?_⟩
  · linarith [(min_le_left (min a₁ a₂) a₃).trans (min_le_left a₁ a₂), le_abs_self K]
  · linarith [(le_max_left b₁ b₂).trans (le_max_left (max b₁ b₂) b₃), le_abs_self K]

end TwoBordism

namespace TwoCell

open TwoBordism

/-- The class without orientation of a horizontal composite along the empty object is the sum of
the classes. -/
theorem toUnorientedBord_hcomp {ε : Type} [InvolutiveNeg ε]
    {M M' N N' : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}
    (x : TwoCell M M') (y : TwoCell N N') :
    UnorientedBord.sumHom x.toUnorientedBord y.toUnorientedBord ≫ (M'.unorientedCompIso N').hom =
      (M.unorientedCompIso N).hom ≫ (x.hcomp y).toUnorientedBord := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := TwoBordism.exists_isHorizComp S T
  rw [TwoCell.hcomp_mk hU]
  obtain ⟨ℓ, hℓ, η, hη, hSη, -, hU₁, hU₂⟩ := hU
  obtain ⟨a, b, hS', hT', hU', hla, hlb⟩ := exists_isStraight_profile S T U hℓ
  rw [TwoCell.toUnorientedBord_mk hS', TwoCell.toUnorientedBord_mk hT',
    TwoCell.toUnorientedBord_mk hU']
  refine hS'.unorientedSlabHom_parts hT' hU' (g := id) (isSignedMap_id _)
    (isSignedMap_shearMap T hℓ.contDiff)
    (isOpen_leftOfCurve hℓ.contDiff.continuous) (isOpen_rightOfCurve hℓ.contDiff.continuous)
    (hU₁.symm.mono fun q (hq : q.2.1 < ℓ q.1) ↦ show q.2.1 < ℓ q.1 + η by linarith)
    (hU₂.symm.mono fun q (hq : ℓ q.1 < q.2.1) ↦ show ℓ q.1 - η < q.2.1 by linarith)
    (fun q hq ↦ time_lt_of_agreeOn hSη hη hq)
    (fun q hq ↦ show ℓ q.1 < q.2.1 + ℓ q.1 by linarith [T.time_pos hq])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) injective_id.injOn (injective_shearMap ℓ).injOn
    (fun p hp q hq h ↦ ?_) (subset_union_shearMap hη hU₁ hU₂)
    (M.compDiffeomorph N) ?_ ?_ (M'.compDiffeomorph N') ?_ ?_
  · obtain rfl : p = shearMap ℓ q := h
    have h' : q.2.1 + ℓ q.1 < ℓ q.1 := time_lt_of_agreeOn hSη hη hp
    linarith [T.time_pos hq]
  · exact fun x s _ ↦ Prod.ext rfl (M.incl_compDiffeomorph_inl N x).symm
  · intro x s hs
    rw [M.incl_compDiffeomorph_inr N x, shearMap, hla s (by linarith [hs.2])]
    rfl
  · exact fun x s _ ↦ Prod.ext rfl (M'.incl_compDiffeomorph_inl N' x).symm
  · intro x s hs
    rw [M'.incl_compDiffeomorph_inr N' x, shearMap, hlb s (by linarith [hs.1])]
    rfl

variable {M M' N N' : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}

/-- The class of a horizontal composite along the empty object is the sum of the classes. -/
theorem toBord_hcomp (x : TwoCell M M') (y : TwoCell N N') :
    Bord.sumHom x.toBord y.toBord ≫ (M'.compIso N').hom =
      (M.compIso N).hom ≫ (x.hcomp y).toBord := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := TwoBordism.exists_isHorizComp S T
  rw [TwoCell.hcomp_mk hU]
  obtain ⟨ℓ, hℓ, η, hη, hSη, -, hU₁, hU₂⟩ := hU
  obtain ⟨a, b, hS', hT', hU', hla, hlb⟩ := exists_isStraight_profile S T U hℓ
  rw [TwoCell.toBord_mk hS', TwoCell.toBord_mk hT', TwoCell.toBord_mk hU']
  refine hS'.slabHom_parts hT' hU' (g := id) (isSignedMap_id _)
    (isSignedMap_shearMap T hℓ.contDiff)
    (isOpen_leftOfCurve hℓ.contDiff.continuous) (isOpen_rightOfCurve hℓ.contDiff.continuous)
    (hU₁.symm.mono fun q (hq : q.2.1 < ℓ q.1) ↦ show q.2.1 < ℓ q.1 + η by linarith)
    (hU₂.symm.mono fun q (hq : ℓ q.1 < q.2.1) ↦ show ℓ q.1 - η < q.2.1 by linarith)
    (fun q hq ↦ time_lt_of_agreeOn hSη hη hq)
    (fun q hq ↦ show ℓ q.1 < q.2.1 + ℓ q.1 by linarith [T.time_pos hq])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) injective_id.injOn (injective_shearMap ℓ).injOn
    (fun p hp q hq h ↦ ?_) (subset_union_shearMap hη hU₁ hU₂)
    (M.compDiffeomorph N) (M.isOrientationPreserving_compDiffeomorph N) ?_ ?_
    (M'.compDiffeomorph N') (M'.isOrientationPreserving_compDiffeomorph N') ?_ ?_
  · obtain rfl : p = shearMap ℓ q := h
    have h' : q.2.1 + ℓ q.1 < ℓ q.1 := time_lt_of_agreeOn hSη hη hp
    linarith [T.time_pos hq]
  · exact fun x s _ ↦ Prod.ext rfl (M.incl_compDiffeomorph_inl N x).symm
  · intro x s hs
    rw [M.incl_compDiffeomorph_inr N x, shearMap, hla s (by linarith [hs.2])]
    rfl
  · exact fun x s _ ↦ Prod.ext rfl (M'.incl_compDiffeomorph_inl N' x).symm
  · intro x s hs
    rw [M'.incl_compDiffeomorph_inr N' x, shearMap, hlb s (by linarith [hs.1])]
    rfl

/-- The class of a whiskered 2-cell is the sum of a cylinder and the class. -/
theorem toBord_hcomp_id_left (x : TwoCell N N') :
    Bord.sumHom (𝟙 M.toObj) x.toBord ≫ (M.compIso N').hom =
      (M.compIso N).hom ≫ ((TwoCell.mk (TwoBordism.id M)).hcomp x).toBord := by
  rw [← TwoCell.toBord_mk_id M]
  exact toBord_hcomp _ x

end TwoCell

end Canon

import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumCoherence

/-!
# The squares of the unitors of disjoint union

The unit diffeomorphism on the left, and the inverse of a diffeomorphism over diffeomorphisms of
the ends, give the squares of the two unitors of disjoint union.

## Main definitions

* `Canon.Bordism.Iso.sumEmptyLeft e f hl hl'`;
* `Canon.Bordism.Iso.invertSquare Φ`.

## Main statements

* `Canon.CornerBordism.isEquivalentVia_sum_emptyLeft`, `Canon.CornerBordism.isEquivalentVia_sum_empty_symm`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold

variable {d : ℕ} {X Y X' Y' : ClosedOrientedManifold d}

/-- The unit diffeomorphism of the disjoint union with an empty bordism on the left. -/
def sumEmptyLeft {U V : ClosedOrientedManifold d} [IsEmpty U.carrier] [IsEmpty V.carrier]
    (e : Bordism U V) [IsEmpty e.carrier] (f : Bordism X Y)
    (hl : IsOrientationPreserving (U.disjointUnion X).orientation X.orientation
      ((Diffeomorph.sumComm (𝓡 d) U.carrier ∞ X.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) X.carrier ∞)))
    (hl' : IsOrientationPreserving (V.disjointUnion Y).orientation Y.orientation
      ((Diffeomorph.sumComm (𝓡 d) V.carrier ∞ Y.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) Y.carrier ∞))) :
    Iso ((e.sum f).postcomp _ hl') (f.precomp _ hl) where
  toDiffeomorph := (Diffeomorph.sumComm (collarModel d) e.carrier ∞ f.carrier).trans
    (Diffeomorph.sumEmpty (collarModel d) f.carrier ∞)
  isOrientationPreserving :=
    (isOrientationPreserving_sumEmpty f.orientation e.orientation (n := ∞) (by simp)).comp
      (isOrientationPreserving_sumComm e.orientation f.orientation (n := ∞))
      (Diffeomorph.mdifferentiable _ (by simp)) (Diffeomorph.mdifferentiable _ (by simp))
  inCollar_eq _ := Eventually.of_forall (by
    rintro ⟨a | a, t⟩
    · exact isEmptyElim a
    · rfl)
  outCollar_eq _ := Eventually.of_forall fun _ ↦ rfl

/-- A diffeomorphism of bordisms over diffeomorphisms of their ends, inverted. -/
def invertSquare {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    {hα : IsOrientationPreserving X.orientation Y.orientation α}
    {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
    {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
    {f : Bordism X X'} {g : Bordism Y Y'} (Φ : Iso (f.postcomp β hβ) (g.precomp α hα)) :
    Iso (g.postcomp β.symm hβ.symm_diffeomorph) (f.precomp α.symm hα.symm_diffeomorph) where
  toDiffeomorph := Φ.toDiffeomorph.symm
  isOrientationPreserving := Φ.isOrientationPreserving.symm_diffeomorph
  inCollar_eq y := by
    refine (((α.symm.continuous.prodMap continuous_id).tendsto' (y, (0 : EuclideanHalfSpace 1))
      (α.symm y, 0) rfl).eventually (Φ.inCollar_symm (α.symm y))).mono fun p hp ↦ ?_
    change Φ.toDiffeomorph.symm (g.inCollar p) = f.inCollar (α.symm p.1, p.2)
    have h : g.inCollar p = g.inCollar (α (α.symm p.1), p.2) := by rw [α.apply_symm_apply]
    exact (congrArg Φ.toDiffeomorph.symm h).trans hp
  outCollar_eq x := by
    refine (((β.continuous.prodMap continuous_id).tendsto' (x, (0 : EuclideanHalfSpace 1))
      (β x, 0) rfl).eventually (Φ.outCollar_symm (β x))).mono fun p hp ↦ ?_
    change Φ.toDiffeomorph.symm (g.outCollar (β.symm.symm p.1, p.2)) = f.outCollar p
    exact hp.trans (congrArg f.outCollar (Prod.ext (β.symm_apply_apply p.1) rfl))

end Canon.Bordism.Iso

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

/-- An empty bordism with corners is a unit of the disjoint union on the left. -/
theorem isEquivalentVia_sum_emptyLeft {U U₁ : ClosedOrientedManifold d} [IsEmpty U.carrier]
    [IsEmpty U₁.carrier]
    {R R' : Bordism U U₁} [IsEmpty R.carrier] [IsEmpty R'.carrier] (E : CornerBordism R R')
    [IsEmpty E.carrier] (M : CornerBordism W W')
    (hl : IsOrientationPreserving (U.disjointUnion X).orientation X.orientation
      ((Diffeomorph.sumComm (𝓡 d) U.carrier ∞ X.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) X.carrier ∞)))
    (hl' : IsOrientationPreserving (U₁.disjointUnion Y).orientation Y.orientation
      ((Diffeomorph.sumComm (𝓡 d) U₁.carrier ∞ Y.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) Y.carrier ∞))) :
    IsEquivalentVia ((E.sum M).postcompTarget _ hl')
      (((M.precompSource _ hl).precomp (Bordism.Iso.sumEmptyLeft R W hl hl')).postcomp
        (Bordism.Iso.sumEmptyLeft R' W' hl hl').symm)
      ((Diffeomorph.sumComm (cornerModel d) E.carrier ∞ M.carrier).trans
        (Diffeomorph.sumEmpty (cornerModel d) M.carrier ∞)).continuous.connectedComponentsMap := by
  refine ⟨(Diffeomorph.sumComm (cornerModel d) E.carrier ∞ M.carrier).trans
      (Diffeomorph.sumEmpty (cornerModel d) M.carrier ∞),
    (isOrientationPreserving_sumEmpty M.orientation E.orientation (n := ∞) (by simp)).comp
      (isOrientationPreserving_sumComm E.orientation M.orientation (n := ∞))
      (Diffeomorph.mdifferentiable _ (by simp)) (Diffeomorph.mdifferentiable _ (by simp)),
    fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ rfl⟩
  all_goals refine Eventually.of_forall ?_
  · rintro ⟨a | a, t⟩
    exacts [isEmptyElim a, rfl]
  · rintro ⟨a | a, t⟩
    exacts [isEmptyElim a, rfl]
  · rintro ⟨⟨a | a, u⟩, t⟩
    exacts [isEmptyElim a, rfl]
  · exact fun _ ↦ rfl

/-- An empty bordism with corners is a unit of the disjoint union on the right, read backwards. -/
theorem isEquivalentVia_sum_empty_symm {U U₁ : ClosedOrientedManifold d} [IsEmpty U.carrier]
    [IsEmpty U₁.carrier]
    {R R' : Bordism U U₁} [IsEmpty R.carrier] [IsEmpty R'.carrier] (M : CornerBordism W W')
    (E : CornerBordism R R') [IsEmpty E.carrier]
    (hr : IsOrientationPreserving (X.disjointUnion U).orientation X.orientation
      (Diffeomorph.sumEmpty (𝓡 d) X.carrier (M' := U.carrier) ∞))
    (hr' : IsOrientationPreserving (Y.disjointUnion U₁).orientation Y.orientation
      (Diffeomorph.sumEmpty (𝓡 d) Y.carrier (M' := U₁.carrier) ∞)) :
    IsEquivalentVia (M.postcompTarget _ hr'.symm_diffeomorph)
      ((((M.sum E).precompSource _ hr.symm_diffeomorph).precomp
        (Bordism.Iso.invertSquare (Bordism.Iso.sumEmpty W R hr hr'))).postcomp
          (Bordism.Iso.invertSquare (Bordism.Iso.sumEmpty W' R' hr hr')).symm)
      (Diffeomorph.sumEmpty (cornerModel d) M.carrier (M' := E.carrier)
          ∞).symm.continuous.connectedComponentsMap := by
  refine ⟨(Diffeomorph.sumEmpty (cornerModel d) M.carrier (M' := E.carrier) ∞).symm,
    IsOrientationPreserving.symm_diffeomorph
      (isOrientationPreserving_sumEmpty M.orientation E.orientation (n := ∞) (by simp)),
    fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ rfl⟩
  all_goals refine Eventually.of_forall ?_
  · exact fun _ ↦ rfl
  · exact fun _ ↦ rfl
  · exact fun _ ↦ rfl
  · rintro ⟨⟨a | a, u⟩, t⟩
    exacts [rfl, isEmptyElim a]

end Canon.CornerBordism

end

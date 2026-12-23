/-
Tests for the orientation double covers of closed manifolds and of bordisms.
-/
import Canon.Bordism.Reverse
import Canon.Bordism.Unoriented.Witnesses.NonOrientable
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Links2.Bordism.OrientationDouble
import Canon.Lemmas.Links2.OrientationCover
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Published2.Bordism.ForgetOrientation
import Canon.Published2.Bordism.OrientationDouble

/-!
# Tests for the orientation double covers of closed manifolds and of bordisms

* The double cover of a closed manifold maps to it by a covering map with two points in every
  fibre, and the orientation at `(x, o)` is `o`.
* The double covers of closed manifolds and of bordisms are their orientation coverings
  `Published2.OrientationCover`, with the canonical orientations.
* For an oriented manifold it is the disjoint union of the manifold and the manifold with the
  opposite orientation, so for a point it has a positive and a negative point.
* For a connected manifold that is not orientable, like the Klein bottle, it is connected.
* The collars of the double cover of a bordism lie over the collars of the bordism.
* Equivalent bordisms have equivalent double covers, and the double cover of a cylinder is a
  cylinder.
* The double cover of the Klein bottle, as a bordism from the empty manifold to itself, is
  connected.
-/

noncomputable section

namespace Published2.Bordism.OrientationDoubleSanity

open Module Manifold Manifold.TwistedIBundle
open scoped Manifold ContDiff

variable {m : ℕ}

/-! ### The orientation covering -/

/-- Keeping the pairs of a point and an orientation is a diffeomorphism from the orientation
covering of a manifold to the cover with the same points, and it preserves the orientations. -/
private theorem exists_diffeomorph_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] :
    ∃ φ : OrientationCover I S ≃ₘ^∞⟮I, I⟯ Cover I S,
      (∀ ξ, φ ξ = Cover.mk ξ.proj ξ.localOrientation) ∧
        OrientationCover.orientation.Preserves Cover.orientation φ := by
  let f : OrientationCover I S → Cover I S := fun ξ => Cover.mk ξ.proj ξ.localOrientation
  have hf : IsLocalDiffeomorph I I ∞ f := fun ξ =>
    IsLocalDiffeomorphAt.of_comp_left continuous_id.continuousAt
      (Cover.isLocalDiffeomorph_proj (n := ∞) _) (OrientationCover.isLocalDiffeomorph_proj ∞ ξ)
  refine ⟨hf.diffeomorphOfBijective ⟨fun _ _ h => h, fun ξ => ⟨ξ, rfl⟩⟩, fun _ => rfl, fun ξ => ?_⟩
  have h : (mfderiv I I f ξ : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    (OrientationCover.mfderiv_eq_of_proj_eq ((hf ξ).mdifferentiableAt (by simp))
      (Filter.EventuallyEq.refl _ _)).trans (OrientationCover.mfderiv_proj ξ)
  show CarriesOrientation (E := E) (E' := E) (OrientationCover.orientation.toFun ξ)
    (Cover.orient (f ξ)) (mfderiv I I f ξ)
  rw [h, OrientationCover.orientation_toFun]
  exact CarriesOrientation.id _

/-- The double cover of a closed manifold is its orientation covering, with the canonical
orientation. -/
theorem exists_diffeomorph_manifoldDouble (M : Unoriented.BordismB.ClosedManifold m) :
    ∃ φ : OrientationCover (𝓡 m) M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (manifoldDouble M).carrier,
      (∀ ξ, φ ξ = (Cover.mk ξ.proj ξ.localOrientation : Cover (𝓡 m) M.carrier)) ∧
        OrientationCover.orientation.Preserves (manifoldDouble M).orientation φ :=
  exists_diffeomorph_cover

/-- The double cover of a bordism is its orientation covering, with the canonical orientation. -/
theorem exists_diffeomorph_bordismDouble {M N : Unoriented.BordismB.ClosedManifold m}
    (W : Unoriented.BordismB M N) :
    ∃ φ : OrientationCover (𝓡∂ (m + 1)) W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
        (bordismDouble W).carrier,
      (∀ ξ, φ ξ = (Cover.mk ξ.proj ξ.localOrientation : Cover (𝓡∂ (m + 1)) W.carrier)) ∧
        OrientationCover.orientation.Preserves (bordismDouble W).orientation φ :=
  exists_diffeomorph_cover

/-! ### Closed manifolds -/

/-- The projection of the double cover is a covering map. -/
theorem isCoveringMap_proj (M : Unoriented.BordismB.ClosedManifold m) :
    IsCoveringMap (Cover.proj : (manifoldDouble M).carrier → M.carrier) :=
  Cover.isCoveringMap_proj

/-- Every fibre of the projection has two points. -/
theorem card_fibre (M : Unoriented.BordismB.ClosedManifold m) (x : M.carrier) :
    Set.ncard {ξ : (manifoldDouble M).carrier | Cover.proj ξ = x} = 2 := by
  obtain ⟨ξ, rfl⟩ := Cover.surjective_proj (I := 𝓡 m) x
  have h : {η : Cover (𝓡 m) M.carrier | Cover.proj η = Cover.proj ξ} = {ξ, Cover.deck ξ} := by
    ext η
    refine ⟨fun h => Cover.eq_or_eq_deck_of_proj_eq h, ?_⟩
    rintro (rfl | rfl)
    · rfl
    · rfl
  exact (congrArg Set.ncard h).trans (Set.ncard_pair (Cover.deck_ne ξ).symm)

/-- The double cover has twice as many points. -/
theorem card_manifoldDouble (M : Unoriented.BordismB.ClosedManifold m) :
    Nat.card (manifoldDouble M).carrier = 2 * Nat.card M.carrier := by
  obtain ⟨o⟩ := nonempty_orientation_fin_finrank (EuclideanSpace ℝ (Fin m))
  have h2 : Nat.card (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))))) = 2 :=
    Nat.card_eq_two_iff.2 ⟨o, -o, Ray.ne_neg_self o, Set.eq_univ_of_forall fun o' =>
      orientation_fin_finrank_eq_or_eq_neg _ o' o⟩
  have e : Cover (𝓡 m) M.carrier ≃ M.carrier × _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :=
    { toFun := fun ξ => (Cover.proj ξ, Cover.orient ξ)
      invFun := fun q => Cover.mk q.1 q.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_prod, h2, mul_comm])

/-- The orientation at the point `(x, o)` is `o`. -/
theorem orientation_toFun (M : Unoriented.BordismB.ClosedManifold m) (x : M.carrier)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))))) :
    (manifoldDouble M).orientation.toFun (Cover.mk x o : Cover (𝓡 m) M.carrier) = o :=
  rfl

/-- The double cover of an oriented manifold is the disjoint union of the manifold and the
manifold with the opposite orientation. -/
theorem exists_diffeomorph_sum_reverse (M : BordismB.ClosedOrientedManifold m) :
    ∃ φ : (M.sum M.reverse).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (manifoldDouble (underlyingManifold M)).carrier,
      (M.sum M.reverse).orientation.Preserves
        (manifoldDouble (underlyingManifold M)).orientation φ := by
  have hid : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ (id : M.carrier → M.carrier) :=
    (Diffeomorph.refl (𝓡 m) M.carrier ∞).isLocalDiffeomorph
  let f : M.carrier ⊕ M.carrier → Cover (𝓡 m) M.carrier :=
    Sum.elim (OrientationCover.lift M.orientation id hid)
      (OrientationCover.lift (-M.orientation) id hid)
  have hf : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ f :=
    isLocalDiffeomorph_sum_iff.2 ⟨OrientationCover.isLocalDiffeomorph_lift _ _ _,
      OrientationCover.isLocalDiffeomorph_lift _ _ _⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (congrArg Cover.proj h)
      · have hxy : x = y := congrArg Cover.proj h
        subst hxy
        exact absurd (h.trans (OrientationCover.lift_neg M.orientation id hid x)).symm
          (Cover.deck_ne _)
      · have hxy : x = y := congrArg Cover.proj h
        subst hxy
        exact absurd ((OrientationCover.lift_neg M.orientation id hid x).symm.trans h)
          (Cover.deck_ne _)
      · exact congrArg Sum.inr (congrArg Cover.proj h)
    · intro ξ
      rcases Cover.eq_or_eq_deck_of_proj_eq (η := ξ)
        (ξ := OrientationCover.lift M.orientation id hid (Cover.proj ξ)) rfl with h | h
      · exact ⟨Sum.inl (Cover.proj ξ), h.symm⟩
      · exact ⟨Sum.inr (Cover.proj ξ),
          (OrientationCover.lift_neg M.orientation id hid (Cover.proj ξ)).trans h.symm⟩
  exact ⟨hf.diffeomorphOfBijective hbij, (Orientation.preserves_sum_iff _ _ _ _).2
    ⟨OrientationCover.preserves_lift _ _ _, OrientationCover.preserves_lift _ _ _⟩⟩

/-- The double cover of a connected manifold that is not orientable is connected. -/
theorem connectedSpace_of_not_isOrientableB (M : Unoriented.BordismB.ClosedManifold m)
    [ConnectedSpace M.carrier] (h : ¬ IsOrientableB (𝓡 m) M.carrier) :
    ConnectedSpace (manifoldDouble M).carrier :=
  Cover.connectedSpace_of_not_isOrientableB h

instance : BoundarylessManifold (𝓡∂ 2) KleinBottle where
  isInteriorPoint' x := by
    have h : x ∉ (𝓡∂ 2).boundary KleinBottle := by simp [KleinBottle.boundary_eq_empty]
    rwa [← ModelWithCorners.compl_interior, Set.notMem_compl_iff] at h

/-- The Klein bottle, as a closed surface. -/
def kleinBottle : Unoriented.BordismB.ClosedManifold 2 where
  carrier := OverEuclidean 2 KleinBottle

/-- The double cover of the Klein bottle is connected, so it is not two copies of the Klein
bottle. -/
theorem connectedSpace_kleinBottle : ConnectedSpace (manifoldDouble kleinBottle).carrier :=
  have : ConnectedSpace kleinBottle.carrier := inferInstanceAs (ConnectedSpace KleinBottle)
  connectedSpace_of_not_isOrientableB kleinBottle fun h =>
    KleinBottle.not_isOrientable ((OverEuclidean.isOrientable_iff 2 KleinBottle).1 h)

/-- The double cover of a finite set of points has as many positive as negative points. -/
theorem signedCount_manifoldDouble (M : BordismB.ClosedOrientedManifold 0) :
    BordismB.signedCount (manifoldDouble (underlyingManifold M)) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_sum_reverse M
  refine (BordismB.signedCount_eq_of_preserves φ.toEquiv hφ).symm.trans ?_
  refine (BordismB.signedCount_sum M M.reverse).trans ?_
  exact (congrArg _ (BordismB.signedCount_neg M)).trans (add_neg_cancel _)

/-! ### Bordisms -/

variable {M N : Unoriented.BordismB.ClosedManifold m} (W : Unoriented.BordismB M N)

/-- The orientation of the double cover of a bordism at the point `(x, o)` is `o`. -/
theorem bordismDouble_orientation_toFun (x : W.carrier)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))))) :
    (bordismDouble W).orientation.toFun (Cover.mk x o : Cover (𝓡∂ (m + 1)) W.carrier) = o :=
  rfl

/-- The incoming collar lies over the incoming collar of the bordism. -/
theorem proj_inCollar (t : EuclideanHalfSpace 1) (ξ : (manifoldDouble M).carrier) :
    Cover.proj ((bordismDouble W).inCollar (t, ξ)) = W.inCollar (t, Cover.proj ξ) :=
  rfl

/-- The outgoing collar lies over the outgoing collar of the bordism. -/
theorem proj_outCollar (t : EuclideanHalfSpace 1) (ξ : (manifoldDouble N).carrier) :
    Cover.proj ((bordismDouble W).outCollar (t, ξ)) = W.outCollar (t, Cover.proj ξ) :=
  rfl

/-- Equivalent bordisms have equivalent double covers. -/
theorem bordismDouble_equiv {W' : Unoriented.BordismB M N} (h : W.Equiv W') :
    (bordismDouble W).Equiv (bordismDouble W') :=
  bordismDouble_congr h

/-- The double cover of the cylinder is the cylinder over the double cover. -/
theorem cylinder_equiv (M : Unoriented.BordismB.ClosedManifold m) :
    (BordismB.cylinder (manifoldDouble M)).Equiv
      (bordismDouble (Unoriented.BordismB.cylinder M)) :=
  bordismDouble_cylinder M

/-- The double cover of the Klein bottle, as a bordism from the empty manifold to itself, is
connected. -/
theorem connectedSpace_bordismDouble_kleinBottle :
    ConnectedSpace (bordismDouble Unoriented.BordismB.kleinBottle).carrier :=
  have : ConnectedSpace Unoriented.BordismB.kleinBottle.carrier :=
    inferInstanceAs (ConnectedSpace KleinBottle)
  Cover.connectedSpace_of_not_isOrientableB Unoriented.BordismB.not_isOrientable_kleinBottle

end Published2.Bordism.OrientationDoubleSanity

end

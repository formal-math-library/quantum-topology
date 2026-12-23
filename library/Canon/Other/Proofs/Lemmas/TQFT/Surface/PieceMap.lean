import Canon.Other.Proofs.Lemmas.TQFT.Surface.Piece

/-!
# Diffeomorphisms of pieces

A diffeomorphism of the surrounding manifolds which carries one piece onto another, and the germs
of its collars onto those of the other, makes their bordisms equivalent, also with orientations if
it preserves them.

## Main results

* `SmoothPiece.exists_diffeomorph`;
* `SmoothPiece.isEquivalent_of_diffeomorph`, `CollaredPiece.isEquivalent_of_diffeomorph`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {d : ℕ} {M M' : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel d) ∞ M] [TopologicalSpace M']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M']
  [IsManifold (collarModel d) ∞ M']

namespace SmoothPiece

variable {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A]
  [IsManifold (𝓡 d) ∞ A] [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B]
  [IsManifold (𝓡 d) ∞ B]

/-- A diffeomorphism of the surrounding manifolds which carries a piece and the germs of its
collars onto another piece restricts to a diffeomorphism of the pieces. -/
theorem exists_diffeomorph (P : SmoothPiece (d := d) M A B) (P' : SmoothPiece (d := d) M' A B)
    (G : M ≃ₘ^∞⟮collarModel d, collarModel d⟯ M')
    (hcarrier : ∀ q, G q ∈ P'.carrier ↔ q ∈ P.carrier)
    (hin : ∀ x, G ∘ P.inMap =ᶠ[𝓝 (x, 0)] P'.inMap)
    (hout : ∀ y, G ∘ P.outMap =ᶠ[𝓝 (y, 0)] P'.outMap) :
    ∃ φ : P.Space ≃ₘ^∞⟮collarModel d, collarModel d⟯ P'.Space,
      (∀ q, P'.val (φ q) = G (P.val q)) ∧
      (∀ x, φ ∘ P.inIncl =ᶠ[𝓝 (x, 0)] P'.inIncl) ∧
      ∀ y, φ ∘ P.outIncl =ᶠ[𝓝 (y, 0)] P'.outIncl := by
  let φ : P.Space → P'.Space := fun q ↦ ⟨G (P.val q), (hcarrier _).2 (P.val_mem q)⟩
  have hφc : Continuous φ := (G.continuous.comp P.continuous_val).subtype_mk _
  have hinner : ∀ w ∈ P.inner, G w ∈ P'.inner := fun w hw ↦ by
    refine ⟨(hcarrier w).2 hw.1, ?_⟩
    rintro (⟨⟨x, t⟩, (rfl : t = 0), hx⟩ | ⟨⟨y, t⟩, (rfl : t = 0), hy⟩)
    · exact hw.2 (.inl ⟨(x, 0), rfl, G.injective ((hin x).self_of_nhds.trans hx)⟩)
    · exact hw.2 (.inr ⟨(y, 0), rfl, G.injective ((hout y).self_of_nhds.trans hy)⟩)
  have hl : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ φ := fun q ↦ by
    by_cases hq : P.val q ∈ P.inner
    · exact IsLocalDiffeomorphAt.of_comp (f := P'.val)
        (P'.isLocalDiffeomorphAt_val (q := φ q) (hinner _ hq)) hφc.continuousAt
        ((P.isLocalDiffeomorphAt_val hq).comp (K := collarModel d) (P := M')
          (G.isLocalDiffeomorph _))
    obtain ⟨(w | ⟨x, t⟩) | ⟨y, t⟩, rfl⟩ := P.surjective_cover q
    · exact absurd w.2 hq
    · obtain rfl : t = 0 := P.inMap_notMem_inner_iff.1 hq
      exact (P.isLocalDiffeomorph_inIncl _).of_comp_right
        ((P'.isLocalDiffeomorph_inIncl _).congr_of_eventuallyEq
          ((hin x).mono fun p hp ↦ P'.val_injective hp))
    · obtain rfl : t = 0 := P.outMap_notMem_inner_iff.1 hq
      exact (P.isLocalDiffeomorph_outIncl _).of_comp_right
        ((P'.isLocalDiffeomorph_outIncl _).congr_of_eventuallyEq
          ((hout y).mono fun p hp ↦ P'.val_injective hp))
  have hb : Bijective φ := by
    refine ⟨fun u v h ↦ P.val_injective (G.injective (congrArg P'.val h)), fun r ↦ ?_⟩
    have hr : G.symm (P'.val r) ∈ P.carrier := by
      rw [← hcarrier, G.apply_symm_apply]
      exact P'.val_mem r
    exact ⟨⟨_, hr⟩, P'.val_injective (G.apply_symm_apply _)⟩
  exact ⟨Manifold.diffeomorphOfBijectiveLocal φ hl hb, fun _ ↦ rfl,
    fun x ↦ (hin x).mono fun p hp ↦ P'.val_injective hp,
    fun y ↦ (hout y).mono fun p hp ↦ P'.val_injective hp⟩

/-- Such a diffeomorphism makes the bordisms of the pieces equivalent. -/
theorem isEquivalent_of_diffeomorph [T2Space M] [T2Space M'] {X Y : ClosedManifold d}
    (P : SmoothPiece (d := d) M X.carrier Y.carrier)
    (P' : SmoothPiece (d := d) M' X.carrier Y.carrier)
    (G : M ≃ₘ^∞⟮collarModel d, collarModel d⟯ M')
    (hcarrier : ∀ q, G q ∈ P'.carrier ↔ q ∈ P.carrier)
    (hin : ∀ x, G ∘ P.inMap =ᶠ[𝓝 (x, 0)] P'.inMap)
    (hout : ∀ y, G ∘ P.outMap =ᶠ[𝓝 (y, 0)] P'.outMap) :
    UnorientedBordism.IsEquivalent P.toUnorientedBordism P'.toUnorientedBordism :=
  let ⟨φ, _, h⟩ := exists_diffeomorph P P' G hcarrier hin hout
  ⟨φ, h⟩

end SmoothPiece

namespace CollaredPiece

variable [T2Space M] [T2Space M'] {o : ManifoldOrientation (collarModel d) M}
  {o' : ManifoldOrientation (collarModel d) M'} {A B : ClosedOrientedManifold d}

/-- An orientation-preserving diffeomorphism of the surrounding manifolds which carries a piece and
the germs of its collars onto another piece makes their bordisms equivalent. -/
theorem isEquivalent_of_diffeomorph (P : CollaredPiece o A B) (P' : CollaredPiece o' A B)
    (G : M ≃ₘ^∞⟮collarModel d, collarModel d⟯ M') (hG : IsOrientationPreserving o o' G)
    (hcarrier : ∀ q, G q ∈ P'.carrier ↔ q ∈ P.carrier)
    (hin : ∀ x, G ∘ P.inMap =ᶠ[𝓝 (x, 0)] P'.inMap)
    (hout : ∀ y, G ∘ P.outMap =ᶠ[𝓝 (y, 0)] P'.outMap) :
    Bordism.IsEquivalent P.toBordism P'.toBordism := by
  obtain ⟨φ, hφ, hφin, hφout⟩ :=
    P.toSmoothPiece.exists_diffeomorph P'.toSmoothPiece G hcarrier hin hout
  refine ⟨φ, fun q ↦ ?_, hφin, hφout⟩
  exact PreservesOrientationAt.of_comp_left (o' := P'.orientation) (g := P'.val)
    (P'.isOrientationPreserving_val _)
    ((PreservesOrientationAt.comp (g := G) (hG _) (P.isOrientationPreserving_val q)
      (G.mdifferentiable (by simp) _)
      ((P.contMDiff_val _).mdifferentiableAt (by simp))).congr (.of_forall fun r ↦ hφ r))
    ((P'.contMDiff_val _).mdifferentiableAt (by simp))
    (φ.mdifferentiable (by simp) _)

end CollaredPiece

end Canon

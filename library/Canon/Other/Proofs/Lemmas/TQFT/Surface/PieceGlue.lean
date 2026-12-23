import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Piece
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SmoothPieceGlue

/-!
# Gluing pieces of a bordism

A piece that is everything is equivalent to the bordism itself, and two pieces meeting along a
common zero section glue to their union. Critical points on a piece are read in the bordism.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CollaredPiece

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W : Bordism X Y}
  {A B C : ClosedOrientedManifold d} {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel d) ∞ M] {o : ManifoldOrientation (collarModel d) M}

/-- A piece which is all of the bordism, with the same germs of collars, is equivalent to it. -/
theorem isEquivalent_of_univ (P : Bordism.Piece W X Y) (h : P.carrier = univ)
    (hin : ∀ x, P.inMap =ᶠ[𝓝 (x, 0)] W.inCollar)
    (hout : ∀ y, P.outMap =ᶠ[𝓝 (y, 0)] W.outCollar) :
    Bordism.IsEquivalent P.toBordism W := by
  have hl : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ P.val := fun q ↦ by
    by_cases hq : P.val q ∈ P.inner
    · exact P.isLocalDiffeomorphAt_val hq
    obtain ⟨(w | ⟨x, t⟩) | ⟨y, t⟩, rfl⟩ := P.surjective_cover q
    · exact absurd w.2 hq
    · obtain rfl : t = 0 := P.inMap_notMem_inner_iff.1 hq
      exact (P.isLocalDiffeomorph_inIncl _).of_comp_right
        ((W.isLocalDiffeomorph_inCollar _).congr_of_eventuallyEq (hin x))
    · obtain rfl : t = 0 := P.outMap_notMem_inner_iff.1 hq
      exact (P.isLocalDiffeomorph_outIncl _).of_comp_right
        ((W.isLocalDiffeomorph_outCollar _).congr_of_eventuallyEq (hout y))
  have hb : Bijective P.val :=
    ⟨P.val_injective, range_eq_univ.1 (P.range_val.trans h)⟩
  exact ⟨Manifold.diffeomorphOfBijectiveLocal P.val hl hb, P.isOrientationPreserving_val,
    hin, hout⟩

/-- Two pieces that meet only in a common zero section, along which their collars make a local
diffeomorphism, glue to the piece that is their union. -/
theorem isEquivalent_comp [T2Space M] {P : CollaredPiece o A B} {Q : CollaredPiece o B C}
    {R : CollaredPiece o A C}
    (hcarrier : R.carrier = P.carrier ∪ Q.carrier)
    (hinter : P.carrier ∩ Q.carrier ⊆ P.outMap '' {p | p.2 = 0})
    (hzero : ∀ y, P.outMap (y, 0) = Q.inMap (y, 0))
    (hseam : ∀ y, IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞
      (SmoothPiece.seamMap P.toSmoothPiece Q.toSmoothPiece) (y, 0))
    (hin : ∀ x, P.inMap =ᶠ[𝓝 (x, 0)] R.inMap)
    (hout : ∀ z, Q.outMap =ᶠ[𝓝 (z, 0)] R.outMap) :
    Bordism.IsEquivalent (P.toBordism.comp Q.toBordism) R.toBordism := by
  obtain ⟨Φ, hl, hr, hΦin, hΦout⟩ := SmoothPiece.exists_diffeomorph_comp
    (A := ⟨A.carrier⟩) (B := ⟨B.carrier⟩) (C := ⟨C.carrier⟩) (P := P.toSmoothPiece)
    (Q := Q.toSmoothPiece) (R := R.toSmoothPiece) hcarrier hinter hzero hseam hin hout
  set G := P.toBordism.gluing Q.toBordism with hG
  refine ⟨Φ, ?_, hΦin, hΦout⟩
  refine G.isOrientationPreserving_of_away (hc₁ := P.toBordism.isOrientationPreserving_gluing₁ _)
    (hc₂ := P.toBordism.isOrientationReversing_gluing₂ _) Φ.isLocalDiffeomorph (fun w hw ↦ ?_)
    fun w hw ↦ ?_
  · exact PreservesOrientationAt.of_comp_left (o' := R.orientation) (g := R.val)
      (R.isOrientationPreserving_val _)
      (PreservesOrientationAt.congr (P.isOrientationPreserving_val w) (.of_forall fun q ↦ hl q))
      ((R.contMDiff_val _).mdifferentiableAt (by simp))
      (((Φ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp w
        ((G.isLocalDiffeomorphAt_inl hw).mdifferentiableAt (by simp)))
  · exact PreservesOrientationAt.of_comp_left (o' := R.orientation) (g := R.val)
      (R.isOrientationPreserving_val _)
      (PreservesOrientationAt.congr (Q.isOrientationPreserving_val w) (.of_forall fun q ↦ hr q))
      ((R.contMDiff_val _).mdifferentiableAt (by simp))
      (((Φ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp w
        ((G.isLocalDiffeomorphAt_inr hw).mdifferentiableAt (by simp)))

/-- The critical points of a function on a piece are those of the function on the bordism. -/
theorem isCriticalPoint_comp_val_iff (P : CollaredPiece o A B) {f : M → ℝ}
    (hf : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f) {q : P.Space} :
    IsCriticalPoint (collarModel d) (f ∘ P.val) q ↔ IsCriticalPoint (collarModel d) f (P.val q) :=
        by
  have hfd : MDifferentiableAt (collarModel d) 𝓘(ℝ, ℝ) f (P.val q) :=
    (hf _).mdifferentiableAt (by simp)
  have hvd : MDifferentiableAt (collarModel d) (collarModel d) P.val q :=
    (P.contMDiff_val q).mdifferentiableAt (by simp)
  have hc := mfderiv_comp q hfd hvd
  refine ⟨fun h ↦ ⟨hfd, ?_⟩, fun h ↦ ⟨hfd.comp q hvd, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨u, rfl⟩ := (P.bijective_differential_val q).2 v
    exact (DFunLike.congr_fun hc u).symm.trans (DFunLike.congr_fun h.2 u)
  · rw [hc, h.2, ContinuousLinearMap.zero_comp]

end Canon.CollaredPiece

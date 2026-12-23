/-
The linking matrix of a link with a split unknot.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.LinkInvariant
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.LinkingMatrix
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands

/-!
# The linking matrix of a link with a split unknot

## Main results

* `HandleCalculus.gaussLinkingIntegral_eq_zero_of_range_disc`
* `HandleCalculus.linkingMatrix_join_unknot`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric Real
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink rimPoint AreDisjointLoops gaussLinkingIntegral unitPoint)
namespace HandleCalculus

universe w v u

/-- A curve running once round the edge of an embedded disc does not link a loop off the disc. -/
theorem gaussLinkingIntegral_eq_zero_of_range_disc (C : SpatialFramedLink)
    (i : Fin C.numComponents) {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : range (C.curve i) = d '' sphere 0 1) {δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hδ : ContDiff ℝ ∞ δ) (hδp : Periodic δ 1)
    (hmiss : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t, d z ≠ δ t) :
    gaussLinkingIntegral (C.curve i) δ = 0 := by
  set γ := fun t => d (rimPoint t)
  have hγ : ContDiff ℝ ∞ γ := hd.comp Canon.contDiff_rimPoint
  have hγp : Periodic γ 1 := fun t => by simp [γ, Canon.periodic_rimPoint t]
  have hγd : ∀ t, deriv γ t ≠ 0 := fun t h => by
    have e : HasDerivAt γ (fderiv ℝ d (rimPoint t) ((2 * π : ℝ) • (rimPoint t * Complex.I))) t :=
      (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (Canon.deriv_rimPoint t)
    rw [e.deriv, ← map_zero (fderiv ℝ d (rimPoint t))] at h
    have h0 := himm _ (Canon.norm_rimPoint t).le h
    have h1 : rimPoint t ≠ 0 := fun e => by simpa [e] using Canon.norm_rimPoint t
    simp [pi_ne_zero, Complex.I_ne_zero, h1] at h0
  have hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k := fun s t e =>
    Canon.rimPoint_eq_imp (hinj (Canon.rimPoint_mem s) (Canon.rimPoint_mem t) e)
  obtain ⟨r, g, hg⟩ := Canon.exists_circleReparam (C.smooth i) hγ (C.periodic i) hγp
    (C.deriv_ne_zero i) hγd (fun s t h => (C.eq_imp i i s t h).2) hγi (by
      rw [hrim, ← Canon.range_rimPoint, ← range_comp]; rfl)
  have hdis : AreDisjointLoops γ δ :=
    ⟨hγ.of_le (by simp), hδ.of_le (by simp), hγp, hδp, fun s t => hmiss _
      (Canon.rimPoint_mem s) t⟩
  have hzero : gaussLinkingIntegral (fun t => γ (g.toFun t)) δ = 0 :=
    (Canon.gaussLinkingIntegral_comp_circleReparam hγ hδ hdis g .id).trans
      (Canon.gaussLinkingIntegral_eq_zero_of_disc hd (hδ.of_le (by simp)) hδp hmiss)
  have hC : AreDisjointLoops (C.curve i) δ :=
    ⟨(C.smooth i).of_le (by simp), hδ.of_le (by simp), C.periodic i, hδp, fun s t => by
      obtain ⟨z, hz, e⟩ := hrim.subset (mem_range_self s)
      exact e ▸ hmiss z (sphere_subset_closedBall hz) t⟩
  cases r
  · rw [show C.curve i = fun t => γ (g.toFun t) from funext fun t => hg t]
    exact hzero
  · have h := hC.gaussLinkingIntegral_comp_neg
    rw [show (fun t => C.curve i (-t)) = fun t => γ (g.toFun t) from funext fun t => hg t] at h
    have hdg : AreDisjointLoops (fun t => γ (g.toFun t)) δ :=
      ⟨(hγ.comp g.smooth).of_le (by simp), hdis.contDiff_right,
        Canon.periodic_comp_circleReparam hγp g, hδp, fun s t => hdis.apply_ne _ t⟩
    rw [← h, Canon.gaussLinkingIntegral_comp_neg_right hdg, hzero, neg_zero]

/-- A split unknot of framing number zero adds a row and a column of zeros to the linking
matrix. -/
theorem linkingMatrix_join_unknot {F C : SpatialFramedLink} (h : F.IsApart C)
    (hC : C.numComponents = 1) (hf : ∀ i, C.framingNumber i = 0)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : ∀ i, range (C.curve i) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ F.toFramedLink.image) :
    (F.join C h).linkingMatrix.submatrix (SpatialFramedLink.joinEquiv h)
        (SpatialFramedLink.joinEquiv h) =
      Matrix.fromBlocks F.linkingMatrix 0 0 C.linkingMatrix ∧ C.linkingMatrix = 0 := by
  have : Subsingleton (Fin C.numComponents) := by rw [hC]; infer_instance
  set g := SpatialFramedLink.joinEquiv h
  have hzero : ∀ a b, (F.join C h).linkingMatrix (g (.inl a)) (g (.inr b)) = 0 := fun a b => by
    refine (dif_neg (g.injective.ne Sum.inl_ne_inr)).trans
      (Canon.linkingNumber_eq_of_eq_intCast _ ?_)
    show gaussLinkingIntegral ((F.join C h).curve (Fin.castAdd C.numComponents a))
      ((F.join C h).curve (Fin.natAdd F.numComponents b)) = _
    rw [SpatialFramedLink.join_curve_left, SpatialFramedLink.join_curve_right, Int.cast_zero]
    have hdis : AreDisjointLoops (F.curve a) (C.curve b) :=
      ⟨(F.smooth a).of_le (by simp), (C.smooth b).of_le (by simp), F.periodic a, C.periodic b,
        h a b⟩
    rw [← Canon.gaussLinkingIntegral_comm hdis]
    refine gaussLinkingIntegral_eq_zero_of_range_disc C b hd himm hinj (hrim b) (F.smooth a)
      (F.periodic a) fun z hz t e => hmiss z (mem_closedBall_zero_iff.1 hz) ?_
    rw [e, image_toFramedLink F]
    exact mem_iUnion.2 ⟨a, t, rfl⟩
  refine ⟨?_, by ext i j; simp [SpatialFramedLink.linkingMatrix, Subsingleton.elim i j, hf]⟩
  ext (a | b) (a' | b')
  · exact SpatialFramedLink.linkingMatrix_eq_of_curves (by simp [g.injective.eq_iff])
      (SpatialFramedLink.join_curve_left h a) (SpatialFramedLink.join_curve_left h a')
      (SpatialFramedLink.join_framing_left h a)
  · exact hzero a b'
  · exact ((F.join C h).isSymm_linkingMatrix.apply _ _).trans (hzero a' b)
  · exact SpatialFramedLink.linkingMatrix_eq_of_curves (by simp [g.injective.eq_iff])
      (SpatialFramedLink.join_curve_right h b) (SpatialFramedLink.join_curve_right h b')
      (SpatialFramedLink.join_framing_right h b)

end HandleCalculus

end

/-
Tests for the tubular neighbourhoods of concordances.
-/
import Canon.Knot.LinkConcordance.Sanity
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeFraming
import Canon.Published3.Knot.ConcordanceTube

/-!
# Tests for the tubular neighbourhoods of concordances

* The cores of the neighbourhoods are the annuli of a concordance, so the trefoil and the unknot
  have none.
* The product of a tube and the line is one, from a link to itself.
* Turning the discs keeps the solid tubes, adds up, and adds the numbers of turns to the framings.
-/

namespace Published3.ConcordanceTube

open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {oM : Manifold.Orientation (𝓡 3) M} {L L' : Knot.Link (𝓡 3) M n}

/-- At height `0` the neighbourhoods are those of the first link. -/
theorem apply_zero (T : ConcordanceTube oM L L') (i : Fin n) (t : ℝ) (w : ℂ) :
    T i (t, 0, w) = (T.bottom i (t, w), 0) := by
  obtain ⟨ε, hε, h⟩ := T.apply_bottom i
  exact h t 0 w hε

/-- At height `1` the neighbourhoods are those of the second link. -/
theorem apply_one (T : ConcordanceTube oM L L') (i : Fin n) (t : ℝ) (w : ℂ) :
    T i (t, 1, w) = (T.top i (t, w), 1) := by
  obtain ⟨ε, hε, h⟩ := T.apply_top i
  exact h t 1 w (by linarith)

/-- The annuli in the middle of the neighbourhoods join the two links by a concordance. -/
theorem concordant (T : ConcordanceTube oM L L') : L.Concordant L' := by
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
      fun p : ℝ × ℝ => (p.1, p.2, (0 : ℂ)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contMDiff
  have hπ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℂ => (p.1, p.2.1) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.prodMk contDiff_snd.fst).contMDiff
  refine ⟨fun i p => T i (p.1, p.2, 0), fun i => (T.contMDiff' i).comp hι,
    fun i t u => T.periodic' i t u 0, fun i => ?_, fun i => ?_, fun i t u h0 h1 =>
      T.height_mem i t u 0 h0 h1, fun i j s t u v h => ?_, fun i p => ?_⟩
  · obtain ⟨ε, hε, h⟩ := T.apply_bottom i
    exact ⟨ε, hε, fun t u hu => (h t u 0 hu).trans (by rw [T.bottom.core])⟩
  · obtain ⟨ε, hε, h⟩ := T.apply_top i
    exact ⟨ε, hε, fun t u hu => (h t u 0 hu).trans (by rw [T.top.core])⟩
  · obtain ⟨h1, h2, -, h3⟩ := T.injective' i j s t u v 0 0 h
    exact ⟨h1, h2, h3⟩
  · have h1 := mfderiv_comp p ((T.contMDiff' i).mdifferentiable (by simp) (p.1, p.2, 0))
      (hι.mdifferentiable (by simp) p)
    have h2 := mfderiv_comp p (hπ.mdifferentiable (by simp) (p.1, p.2, 0))
      (hι.mdifferentiable (by simp) p)
    intro v w hvw
    have h3 : mfderiv _ _ (T.toFun i ∘ fun p : ℝ × ℝ => (p.1, p.2, (0 : ℂ))) p v =
      mfderiv _ _ (T.toFun i ∘ fun p : ℝ × ℝ => (p.1, p.2, (0 : ℂ))) p w := hvw
    rw [h1] at h3
    have h4 := congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun p : ℝ × ℝ × ℂ => (p.1, p.2.1)) (p.1, p.2, 0)) (T.mfderiv_injective' i _ h3)
    have h5 : (fun p : ℝ × ℝ × ℂ => (p.1, p.2.1)) ∘ (fun p : ℝ × ℝ => (p.1, p.2, (0 : ℂ))) = id :=
      rfl
    rw [h5, mfderiv_id] at h2
    have h6 := fun x => congrArg (fun A => A x) h2
    exact (h6 v).trans (h4.trans (h6 w).symm)

/-- The trefoil and the unknot have no tubular neighbourhood of a concordance, for they are not
concordant. -/
theorem isEmpty_trefoil
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsEmpty (ConcordanceTube o Knot.rightTrefoil.toSphere Knot.unknot.toSphere) :=
  ⟨fun T => Knot.LinkConcordanceSanity.not_concordant_trefoil T.concordant⟩

/-- The product of a tubular neighbourhood of a link and the line. -/
def product (T : Knot.Tube L) (hT : T.PreservesOrientation oM) : ConcordanceTube oM L L where
  toFun i p := (T i (p.1, p.2.2), p.2.1)
  contMDiff' i := ((T.contMDiff_self i).comp
    (contDiff_fst.prodMk contDiff_snd.snd).contMDiff).prodMk contDiff_snd.fst.contMDiff
  periodic' i t u w := by
    simp only [T.periodic]
  mfderiv_injective' i p := by
    let q : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
    let h : ℝ × ℝ × ℂ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))
    have hT := (T.contMDiff_self i).mdifferentiableAt (x := q p) (by simp)
    have h1 := mfderiv_comp p hT q.mdifferentiableAt
    have h2 := (hT.comp p q.mdifferentiableAt).mfderiv_prod h.mdifferentiableAt
    intro v w hvw
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun x => ((T i ∘ q) x, h x)) p v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun x => ((T i ∘ q) x, h x)) p w := hvw
    rw [h2, h1, q.mfderiv_eq, h.mfderiv_eq] at h3
    have h4 : q v = q w := T.mfderiv_self_injective i _ (congrArg Prod.fst h3)
    have h5 : h v = h w := congrArg Prod.snd h3
    have h6 : v.1 = w.1 := (Prod.ext_iff.1 h4).1
    have h7 : v.2.2 = w.2.2 := (Prod.ext_iff.1 h4).2
    exact Prod.ext h6 (Prod.ext h5 h7)
  injective' i j s t u v w z h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4, h5⟩ := T.injective h1
    exact ⟨h3, h2, h4, h5⟩
  bottom := T
  top := T
  apply_bottom i := ⟨1, one_pos, fun _ _ _ _ => rfl⟩
  apply_top i := ⟨1, one_pos, fun _ _ _ _ => rfl⟩
  height_mem i t u w h0 h1 := ⟨h0, h1⟩
  bottom_preserves := hT
  top_preserves := hT

/-- Every link in the 3-sphere has a tubular neighbourhood of a concordance to itself. -/
theorem nonempty_self {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Nonempty (ConcordanceTube (Manifold.sphereOrientation 3) L L) := by
  obtain ⟨T, -, hT, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ
    (Set.subset_univ _)
  exact ⟨product T hT⟩

/-- A point of the neighbourhood with turned discs. -/
theorem twist_apply (T : ConcordanceTube oM L L') (k : Fin n → ℤ) (i : Fin n) (t u : ℝ) (w : ℂ) :
    T.twist k i (t, u, w) = T i (t, u, Complex.exp (k i * (t : ℂ) * Complex.I) * w) := rfl

/-- Turning the discs by no turns changes nothing. -/
theorem twist_zero_apply (T : ConcordanceTube oM L L') (i : Fin n) (p : ℝ × ℝ × ℂ) :
    T.twist 0 i p = T i p := by
  obtain ⟨t, u, w⟩ := p
  simp [twist_apply]

/-- The numbers of turns add up. -/
theorem twist_twist_apply (T : ConcordanceTube oM L L') (k l : Fin n → ℤ) (i : Fin n)
    (p : ℝ × ℝ × ℂ) : (T.twist k).twist l i p = T.twist (k + l) i p := by
  obtain ⟨t, u, w⟩ := p
  rw [twist_apply, twist_apply, twist_apply, ← mul_assoc, ← Complex.exp_add, Pi.add_apply]
  push_cast
  ring_nf

/-- Turning the discs keeps the solid tubes. -/
theorem image_twist (T : ConcordanceTube oM L L') (k : Fin n → ℤ) (i : Fin n) :
    T.twist k i '' {p | ‖p.2.2‖ ≤ 1} = T i '' {p | ‖p.2.2‖ ≤ 1} := by
  have hn : ∀ (m : ℤ) (t : ℝ) (w : ℂ), ‖Complex.exp (m * (t : ℂ) * Complex.I) * w‖ = ‖w‖ := by
    intro m t w
    rw [norm_mul, show (m : ℂ) * (t : ℂ) * Complex.I = ((m * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsub : ∀ (T : ConcordanceTube oM L L') (k : Fin n → ℤ),
      T.twist k i '' {p | ‖p.2.2‖ ≤ 1} ⊆ T i '' {p | ‖p.2.2‖ ≤ 1} := by
    rintro T k _ ⟨⟨t, u, w⟩, hw, rfl⟩
    exact ⟨(t, u, Complex.exp (k i * (t : ℂ) * Complex.I) * w), (hn _ t w).trans_le hw, rfl⟩
  refine (hsub T k).antisymm ?_
  have h := hsub (T.twist k) (-k)
  have h1 : (T.twist k).twist (-k) i = T i := funext fun p => by
    rw [twist_twist_apply, add_neg_cancel, twist_zero_apply]
  rwa [h1] at h

/-- In the 3-sphere the framing of the `i`-th component at the lower end grows by `k i`. -/
theorem linkingNumber_twist_bottom
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : ConcordanceTube (Manifold.sphereOrientation 3) L L') (k : Fin n → ℤ) (i : Fin n) :
    ((T.twist k).bottom.corePair i).sphereLinkingNumber 0 1 =
      (T.bottom.corePair i).sphereLinkingNumber 0 1 + k i :=
  Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation T.bottom_preserves k i

/-- In the 3-sphere the framing of the `i`-th component at the upper end grows by `k i`. -/
theorem linkingNumber_twist_top
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : ConcordanceTube (Manifold.sphereOrientation 3) L L') (k : Fin n → ℤ) (i : Fin n) :
    ((T.twist k).top.corePair i).sphereLinkingNumber 0 1 =
      (T.top.corePair i).sphereLinkingNumber 0 1 + k i :=
  Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation T.top_preserves k i

end Published3.ConcordanceTube

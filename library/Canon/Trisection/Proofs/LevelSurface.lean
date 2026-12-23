/-
The surface of a diagram in the boundary of the model of a piece.
-/
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Trisection.Proofs.DiagramPieces

/-!
# The surface of a diagram in the boundary of the model

The corner chart of the first piece thickens the surface inside the boundary of its model, the
positive side going to the third piece and the negative one to the second.

## Main definitions

* `HandleCalculus.horizontal`: the first axis of the plane.

## Main results

* `HandleCalculus.exists_levelSurface`.
-/

open Set Metric Topology Filter Function Module
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus


/-- The first axis of the plane. -/
def horizontal : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

/-- The coordinates on the first axis. -/
theorem horizontal_apply (v : (EuclideanSpace ℝ (Fin 1))) : horizontal v = !₂[v 0, 0] :=
  rfl

/-- The axis is injective. -/
theorem horizontal_injective : Injective horizontal := fun v w h => by
  ext i
  fin_cases i
  simpa [horizontal_apply] using congrArg (fun u : (EuclideanSpace ℝ (Fin 2)) => u 0) h

/-- The axis lies in the closed upper half of the disc. -/
theorem horizontal_mem_halfDisc {v : (EuclideanSpace ℝ (Fin 1))} (hv : ‖v‖ < 1) :
    horizontal v ∈ Trisection.halfDisc := by
  refine ⟨?_, by simp [horizontal_apply]⟩
  simpa [horizontal_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_one] using hv

/-- The point on the axis has angle `0` or `π`. -/
theorem horizontal_eq_polar (v : (EuclideanSpace ℝ (Fin 1))) :
    horizontal v = Trisection.polar |v 0| (if 0 ≤ v 0 then 0 else π) := by
  split_ifs with h
  · ext i; fin_cases i <;> simp [horizontal_apply, Trisection.polar, abs_of_nonneg h]
  · ext i
    fin_cases i <;> simp [horizontal_apply, Trisection.polar, abs_of_neg (not_le.1 h)]

/-- A point of the circle of radius `r` with positive radius is in a sector exactly when some
angle of it is. -/
theorem polar_mem_sector_iff {r θ : ℝ} (hr : 0 ≤ r) (c : Fin 3) :
    Trisection.polar r θ ∈ Trisection.sector c ↔
      r = 0 ∨ ∃ n : ℤ, θ + n * (2 * π) ∈ Icc (2 * π * (c : ℝ) / 3) (2 * π * ((c : ℝ) + 1) / 3) := by
  constructor
  · rintro ⟨s, φ, hs, h1, h2, e⟩
    refine or_iff_not_imp_left.2 fun hr0 => ?_
    have hrs : r = s := by
      simpa [norm_polar hr, norm_polar hs] using congrArg (fun u : (EuclideanSpace ℝ (Fin 2)) =>
        ‖u‖) e
    subst hrs
    rw [← planeEquiv_exp, ← planeEquiv_exp] at e
    have e' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0) (planeEquiv.injective e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e'.symm
    refine ⟨n, ?_⟩
    have : φ = θ + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    exact this ▸ ⟨h1, h2⟩
  · rintro (rfl | ⟨n, h1, h2⟩)
    · refine ⟨0, 2 * π * (c : ℝ) / 3, le_rfl, le_rfl, ?_, ?_⟩
      · linarith [Real.pi_pos]
      · ext i; fin_cases i <;> simp [Trisection.polar]
    · refine ⟨r, _, hr, h1, h2, ?_⟩
      ext i
      fin_cases i <;> simp [Trisection.polar, Real.cos_add_int_mul_two_pi,
        Real.sin_add_int_mul_two_pi]

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- On the axis the closing of the first piece gives the angles `0` and `2π/3`. -/
theorem IsDiagramTube.map_horizontal (h : IsDiagramTube T X Φ piece) {f :
    (EuclideanSpace ℝ (Fin 4)) → X.carrier}
    {e : T.surface.carrier × (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 4))}
    (hfe : ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π →
      f (e (x, Trisection.polar r θ)) = Φ (x, Trisection.polar r (2 * θ / 3)))
    (x : T.surface.carrier) {v : (EuclideanSpace ℝ (Fin 1))} (hv : ‖v‖ < 1) :
    (f (e (x, horizontal v)) ∈ piece 2 ↔ 0 ≤ v 0) ∧
      (f (e (x, horizontal v)) ∈ piece 1 ↔ v 0 ≤ 0) := by
  have hπ := Real.pi_pos
  have habs : |v 0| < 1 := by
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hv
  have hang : (if 0 ≤ v 0 then (0 : ℝ) else π) ∈ Icc 0 π := by
    split_ifs <;> constructor <;> linarith
  have hsec : ∀ (c : Fin 3) (w : (EuclideanSpace ℝ (Fin 2))),
      Φ (x, w) ∈ piece c ↔ w ∈ Trisection.sector c := fun c w => by
    have := Set.ext_iff.1 (h.preimage_eq c) (x, w)
    simpa using this
  rw [horizontal_eq_polar, hfe x _ _ (abs_nonneg _) habs hang.1 hang.2, hsec, hsec,
    polar_mem_sector_iff (abs_nonneg _), polar_mem_sector_iff (abs_nonneg _), abs_eq_zero]
  constructor
  · constructor
    · rintro (h0 | ⟨n, h1, h2⟩)
      · exact h0.ge
      · by_contra hneg
        rw [if_neg hneg] at h1 h2
        simp only [Fin.val_two, Nat.cast_ofNat] at h1 h2
        rcases le_or_gt n 0 with hn | hn
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
          nlinarith
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
    · intro h0
      exact Or.inr ⟨1, by
        rw [if_pos h0]
        simp only [Fin.val_two, Nat.cast_ofNat, Int.cast_one]
        constructor <;> linarith⟩
  · constructor
    · rintro (h0 | ⟨n, h1, h2⟩)
      · exact h0.le
      · by_contra hpos
        rw [if_pos (not_le.1 hpos).le] at h1 h2
        simp only [Fin.val_one, Nat.cast_one] at h1 h2
        rcases le_or_gt n 0 with hn | hn
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
          nlinarith
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
    · intro h0
      rcases h0.eq_or_lt with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨0, by
          rw [if_neg h0.not_ge]
          simp only [Fin.val_one, Nat.cast_one, Int.cast_zero]
          constructor <;> linarith⟩

/-- The surface thickened in the boundary of the model of a piece: a local
diffeomorphism, injective and open, over the axis of the corner chart. -/
theorem exists_levelSurface {d : Fin 3}
    {e : T.surface.carrier × (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 4))}
    (hel : IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ Trisection.halfDisc))
    (hei : InjOn e (univ ×ˢ Trisection.halfDisc))
    (hem : ∀ x w, w ∈ Trisection.halfDisc → e (x, w) ∈ Trisection.model (T.k d) ∧
      (e (x, w) ∈ frontier (Trisection.model (T.k d)) ↔ w 1 = 0)) :
    ∃ c : T.surface.carrier × (EuclideanSpace ℝ (Fin 1)) → (PieceSplitting.boundary (T.k
      d)).carrier,
      IsOpenEmbedding c ∧ IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c ∧
        ∀ x w, PieceSplitting.incl (c (x, w)) = e (x, horizontal (shrink 1 w)) := by
  set ψ : (EuclideanSpace ℝ (Fin 1)) → (EuclideanSpace ℝ (Fin 2)) := fun w => horizontal (shrink 1
    w) with hψ
  have hmem : ∀ w : (EuclideanSpace ℝ (Fin 1)), ψ w ∈ Trisection.halfDisc := fun w =>
    horizontal_mem_halfDisc (norm_shrink_lt one_pos w)
  have hfr : ∀ q : T.surface.carrier × (EuclideanSpace ℝ (Fin 1)),
      ∃ y, PieceSplitting.incl y = e (q.1, ψ q.2) := fun q => by
    have h1 := ((hem q.1 (ψ q.2) (hmem q.2)).2).2 (by simp [hψ, horizontal_apply])
    rwa [← PieceSplitting.range_incl] at h1
  choose c hc using hfr
  have hψd : ContMDiff (𝓡 1) (𝓡 2) ∞ ψ :=
    horizontal.contMDiff.comp (isLocalDiffeomorph_shrink one_pos).contMDiff
  have hpair : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞
      (Prod.map (id : T.surface.carrier → T.surface.carrier) ψ) :=
    contMDiff_id.prodMap hψd
  have heat : ∀ q : T.surface.carrier × (EuclideanSpace ℝ (Fin 1)),
      IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (Prod.map id ψ q) := fun q =>
    hel ⟨Prod.map id ψ q, mem_univ _, hmem q.2⟩
  have hcomp : ∀ q, ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 4) ∞ (e ∘ Prod.map id ψ) q := fun q =>
    (heat q).contMDiffAt.comp q hpair.contMDiffAt
  have hic : PieceSplitting.incl ∘ c = e ∘ Prod.map id ψ := funext hc
  have hcs : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c := by
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
      (PieceSplitting.toFour : Manifold.SpunDomain.Ambient →ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)))
      (LinearMap.ker_eq_bot.2 PieceSplitting.toFour_injective)
    refine fun q => Manifold.SpunDomain.IsDefining.contMDiffAt_of_comp_val
      (Manifold3.GenusBound.isDefining_profileFun (T.k d) Finset.univ) ?_
    refine ((LinearMap.toContinuousLinearMap L).contMDiff.contMDiffAt.comp q
      (hcomp q)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show _ = L (e (y.1, ψ y.2))
    rw [← hc y]
    exact (LinearMap.congr_fun hL _).symm
  have hbij : ∀ q, Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) c q) := fun q => by
    have hi : Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 4) (e ∘ Prod.map id ψ) q) := by
      rw [mfderiv_comp q ((heat q).contMDiffAt.mdifferentiableAt (by simp))
        (hpair.mdifferentiableAt (by simp))]
      have hd : Injective (mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2))
          (Prod.map (id : T.surface.carrier → T.surface.carrier) ψ) q) := by
        rw [mfderiv_prodMap mdifferentiableAt_id (hψd.mdifferentiableAt (by simp)),
          hψ, show (fun w : (EuclideanSpace ℝ (Fin 1)) => horizontal (shrink 1 w)) = horizontal ∘
            shrink 1 from rfl,
          mfderiv_comp q.2 horizontal.mdifferentiableAt
            ((isLocalDiffeomorph_shrink one_pos).contMDiff.mdifferentiableAt (by simp)),
          mfderiv_id]
        refine Injective.prodMap injective_id (Injective.comp ?_ ?_)
        · rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
          exact horizontal_injective
        · exact ((isLocalDiffeomorph_shrink one_pos q.2).mfderivToContinuousLinearEquiv
            (by simp)).injective
      exact (((heat q).mfderivToContinuousLinearEquiv (by simp)).injective).comp hd
    rw [← hic, mfderiv_comp q (PieceSplitting.contMDiff_incl.mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp))] at hi
    let D : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) := mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) c q
    have hinj : Injective D := fun a b hab => hi
      (show (mfderiv (𝓡 3) (𝓡 4) PieceSplitting.incl (c q)) (D a) =
        (mfderiv (𝓡 3) (𝓡 4) PieceSplitting.incl (c q)) (D b) by rw [hab])
    have hdim : finrank ℝ ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 1))) = finrank ℝ
      (EuclideanSpace ℝ (Fin 3)) := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
    have hsurj : Surjective D := fun v =>
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hdim).1 hinj v
    exact ⟨hinj, hsurj⟩
  have hcl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c := fun q =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' q) (Eventually.of_forall hcs) (hbij q)
  have hci : Injective c := fun p q hpq => by
    have he : e (p.1, ψ p.2) = e (q.1, ψ q.2) := by rw [← hc p, ← hc q, hpq]
    have h1 : (p.1, ψ p.2) = (q.1, ψ q.2) :=
      hei (mk_mem_prod (mem_univ _) (hmem p.2)) (mk_mem_prod (mem_univ _) (hmem q.2)) he
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext h2 ((isOpenEmbedding_shrink one_pos).injective (horizontal_injective h3))
  exact ⟨c, .of_continuous_injective_isOpenMap hcl.contMDiff.continuous hci
    hcl.isLocalHomeomorph.isOpenMap, hcl, fun x w => hc (x, w)⟩

end HandleCalculus

end

import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedUnion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic

/-!
# Graphs in space carried by motions

Graphs in space that the end of an ambient isotopy carries onto one another are isotopic, also with
framed loops added that it carries up to reparametrisation and homotopy of framings.

## Main results

* `Canon.SpaceRibbonGraph.isIsotopic_of_isCarriedBy_id`,
  `Canon.SpaceRibbonGraph.isIsotopic_of_isCarriedBy_motion`,
  `Canon.SpaceRibbonGraph.withLoops_isIsotopic_of_motion`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Framed links carried onto one another up to reparametrisation and homotopy of framings, read
as ribbon graphs, are carried onto one another. -/
theorem SpatialFramedLink.isCarriedBy_toRibbonGraph (L L' : SpatialFramedLink)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hL : ∀ i, ∃ h : CircleReparam, (∀ t, f (L.curve i t) = L'.curve (e i) (h.toFun t)) ∧
      AreFramingsHomotopic (fun t => L'.curve (e i) (h.toFun t))
        (fun t => fderiv ℝ f (L.curve i t) (L.framing i t))
        (fun t => L'.framing (e i) (h.toFun t)))
    (c : Fin L.numComponents → κ) :
    EmbeddedRibbonGraph.IsCarriedBy f (L.toFramedLink.toRibbonGraph (Coupon := Coupon) c).1
      (L'.toFramedLink.toRibbonGraph (Coupon := Coupon) (c ∘ e.symm)).1 := by
  refine ⟨e, Equiv.refl _, Equiv.refl _, fun i => congrArg c (e.symm_apply_apply i),
    fun i => i.elim0, fun d => d.elim0, fun d => d.elim0, fun i => ?_, fun i => i.elim0⟩
  change Fin L.numComponents at i
  obtain ⟨h, hcur, F, hF, hfr, h0, h1⟩ := hL i
  let Φ : ℝ × ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun q =>
    ⟨L'.curve (e i) (h.toFun q.2), F q.1 q.2⟩
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ Φ := by
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun q : ℝ × ℝ =>
          (L'.curve (e i) (h.toFun q.2), uncurry F q) :=
      (((L'.smooth (e i)).comp h.smooth).comp contDiff_snd).contMDiff.prodMk hF.contMDiff
    rw [chartedSpaceSelf_prod] at h2
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞)).comp h2
  refine ⟨h, Φ, ⟨fun t _ => hcur t, hΦ.contMDiffOn, fun u _ t _ => ⟨rfl, ?_⟩, fun t _ => ⟨?_, ?_⟩,
    fun u _ t ht => ht.elim⟩, fun u t => ?_⟩
  · show LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (𝓡 3) (L'.curve (e i)) univ
      (h.toFun t) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), F u t]
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
    show LinearIndependent ℝ ![fderiv ℝ (L'.curve (e i)) (h.toFun t) 1, F u t]
    rw [fderiv_apply_one_eq_deriv]
    refine (LinearIndependent.pair_iff' (L'.deriv_ne_zero (e i) _)).2 fun a ha => ?_
    have hd : deriv (fun t => L'.curve (e i) (h.toFun t)) t =
        deriv h.toFun t • deriv (L'.curve (e i)) (h.toFun t) :=
      (((L'.smooth (e i)).differentiable (by simp) _).hasDerivAt.scomp t
        (h.differentiable t).hasDerivAt).deriv
    refine (hfr u).ne_smul_deriv t (a / deriv h.toFun t) ?_
    rw [hd, smul_smul, div_mul_cancel₀ _ (h.deriv_pos t).ne', ha]
  · show F 0 t = mfderiv (𝓡 3) (𝓡 3) f (L.curve i t) (L.framing i t)
    rw [h0, mfderiv_eq_fderiv]
    rfl
  · show F 1 t = L'.framing (e i) (h.toFun t)
    rw [h1]
  · show (⟨L'.curve (e i) (h.toFun (t + 1)), F u (t + 1)⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨L'.curve (e i) (h.toFun t), F u t⟩
    rw [h.map_add_one, L'.periodic (e i) (h.toFun t), (hfr u).periodic t]

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- Graphs carried onto one another by the identity are isotopic. -/
theorem isIsotopic_of_isCarriedBy_id {G G' : SpaceRibbonGraph r}
    (h : EmbeddedRibbonGraph.IsCarriedBy id G.1 G'.1) : G.IsIsotopic G' :=
  EmbeddedRibbonGraph.IsCarriedBy.isIsotopic h

/-- Graphs carried onto one another by the end of an ambient isotopy are isotopic. -/
theorem isIsotopic_of_isCarriedBy_motion {G G' : SpaceRibbonGraph r} (Φ : AmbientIsotopy)
    (h : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1) : G.IsIsotopic G' := by
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ.toFun p.1 p.2 := by
    have h2 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ.toFun p.1 p.2 := Φ.smooth.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (Φ.toFun s) x) := fun s x => by
    have d1 : Differentiable ℝ (Φ.toFun s) :=
      (Φ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have d2 : Differentiable ℝ (Φ.invFun s) :=
      (Φ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have e := ((d2 _).hasFDerivAt.comp x (d1 x).hasFDerivAt).unique
      ((funext (Φ.left_inv s) : Φ.invFun s ∘ Φ.toFun s = id) ▸ hasFDerivAt_id x)
    rw [mfderiv_eq_fderiv]
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  exact Relation.EqvGen.trans _ _ _
    (G.isIsotopic_map hg (fun s => LeftInverse.injective (Φ.left_inv s)) himm Φ.map_zero)
    (EmbeddedRibbonGraph.IsCarriedBy.isIsotopic (h.map_id
      (hg.comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id))
      (LeftInverse.injective (Φ.left_inv 1)) (himm 1)))

/-- Graphs with loops that an ambient isotopy carries onto one another are isotopic. -/
theorem withLoops_isIsotopic_of_motion {G G' : SpaceRibbonGraph r} (L L' : SpatialFramedLink)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (Φ : AmbientIsotopy)
    (hL : ∀ i, ∃ h : CircleReparam, (∀ t, Φ.toFun 1 (L.curve i t) = L'.curve (e i) (h.toFun t)) ∧
      AreFramingsHomotopic (fun t => L'.curve (e i) (h.toFun t))
        (fun t => fderiv ℝ (Φ.toFun 1) (L.curve i t) (L.framing i t))
        (fun t => L'.framing (e i) (h.toFun t)))
    (hG : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1)
    (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint L'.toFramedLink.image G'.1.image) :
    (G.withLoops L.toFramedLink c hd).IsIsotopic (G'.withLoops L'.toFramedLink (c ∘ e.symm) hd') :=
  isIsotopic_of_isCarriedBy_motion Φ
    ((L.isCarriedBy_toRibbonGraph L' e _ hL c).union hG
      (hd.mono_left (FramedLink.image_toRibbonGraph L.toFramedLink c).le)
      (hd'.mono_left (FramedLink.image_toRibbonGraph L'.toFramedLink _).le))

end SpaceRibbonGraph

end Canon

end

import Canon.Other.Proofs.Lemmas.Skein.EvenIsotopy
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveAnnihilation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeToCore
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Monodromy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.DipoleClosure
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Nonzero
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.NormalisedTrace
import Canon.Other.Proofs.Lemmas.Skein.Threading.TrivialCircle

/-!
# The normalised trace as the value of a closed skein beside the straight strand

For bands through a point of a surface whose cores have product `γ`, the product along the bands
of a twist at one side and an inverse twist at the other, closed round the circle beside the
straight strand over the point, has the value of the graph knot of `γ`, up to a power of the twist
of the colour.

## Main results

* `Canon.BandDipole.exists_apply_bandClosure`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff Real

namespace Canon.BandDipole

variable {g : ℕ} {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]

/-- The product along bands of a twist at one side and an inverse twist at the other is one on
the whole surface, as the sides are isotopic there. -/
theorem apply_closure_twistProduct {r : ℕ} (hr : 2 ≤ r) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    (d : ((StandardCollar.surface g).carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (hd : IsOrientationPreserving ((StandardCollar.surface g).orientation.prod TQFT.circleOrientation)
      N.orientation d)
    {Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K))
    {n : ℕ} {e : Fin n → ℝ × ℝ → (StandardCollar.surface g).carrier}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) :
    Φ (TraceClosure.closure d hd ℂ a (List.ofFn fun i : Fin n =>
        aeval (SkeinAlgebra.mk _ ℂ a ((he i.rev).levelCurve 1).flatLift)
            (Skein.twistPolynomial a r ^ (4 * r - 1)) *
          aeval (SkeinAlgebra.mk _ ℂ a ((he i.rev).levelCurve (-1)).flatLift)
            (Skein.twistPolynomial a r)).prod) =
      Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) := by
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    (inferInstance : ConnectedSpace (HandlebodyProfile.Surface g))
  have ha' : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by rwa [← mul_assoc]
  have hA : IsPrimitiveRoot a (4 * r) := IsPrimitiveRoot.coe_units_iff.1 ha
  rw [← TraceClosure.closure_one d hd, ← sub_eq_zero, ← map_sub, ← map_sub]
  refine TraceClosure.apply_closure_eq_zero d hd (p := 2 * r) (by omega) ha'
    (StandardCollar.isBoundaryCollar g) Φ hΦ ?_
  rw [map_sub, map_one, sub_eq_zero, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun T hT => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hT
  have hiso : ((he i.rev).levelCurve (-1)).IsIsotopic ((he i.rev).levelCurve 1) :=
    ⟨fun s => (he i.rev).levelCurve (2 * Real.smoothTransition s - 1),
      (he i.rev).contMDiff.comp (contMDiff_snd.prodMk_space
        (((contDiff_const.mul Real.smoothTransition.contDiff).sub contDiff_const).contMDiff.comp
          contMDiff_fst)),
      by simp only [Real.smoothTransition.zero, mul_zero, zero_sub],
      by simp only [Real.smoothTransition.one, mul_one]; norm_num⟩
  rw [comp_apply, map_mul, SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ a hiso.flatLift,
    ← aeval_algHom_apply, ← aeval_algHom_apply, ← map_mul, ← pow_succ,
    show 4 * r - 1 + 1 = 4 * r by omega]
  refine (BHMVPlanar.aeval_flatLift_congr hA hr (Nat.cast_ne_zero.2 (by omega)) _
    (Q := 1) fun m hm => ?_).trans (map_one _)
  rw [eval_pow, Skein.eval_twistPolynomial hA hm, eval_one, Skein.Slide.twistValue, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm (m ^ 2 + 2 * m), pow_mul (a : ℂ), ← Units.val_pow_eq_pow_val,
    hA.pow_eq_one, Units.val_one, one_pow, mul_one, Even.neg_one_pow ⟨2 * r * m, by ring⟩]

/-- **The normalised trace is the value of a closed skein beside the straight strand**: for bands
through the point and a piece of the surface with both sides of each, the closure of the product
of twists and inverse twists at the sides, beside the straight strand of colour `j`, has the value
of the normalised trace of the graph knot, up to a power of the twist of the colour, the exponent
the same at all levels. -/
theorem exists_apply_bandClosure
    (d : ((StandardCollar.surface g).carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (hd : IsOrientationPreserving ((StandardCollar.surface g).orientation.prod TQFT.circleOrientation)
      N.orientation d)
    (x₀ : (StandardCollar.surface g).carrier) {n : ℕ}
    (e : Fin n → ℝ × ℝ → (StandardCollar.surface g).carrier)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hpos : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation
      (StandardCollar.surface g).orientation (e i))
    (h0 : ∀ i, e i (0, 0) = x₀)
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) ((StandardCollar.surface g).carrier × Circle))
    (hL : IsGraphKnot x₀ ((List.ofFn fun i => loopClass (he i) (h0 i)).reverse.prod) L)
    {D : LinkDiagram} {U : Finset D.Component}
    (hD : N.IsLinkPresentedBy (L.map d.contMDiff d.injective
      fun x => (d.mfderivToContinuousLinearEquiv (by simp) x).injective) D U)
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] {oF : ManifoldOrientation (𝓡 2) F}
    {ι : F → (StandardCollar.surface g).carrier} (hι : ContMDiff (𝓡 2) (𝓡 2) ∞ ι)
    (hιi : Injective ι)
    (hιo : IsOrientationPreserving oF (StandardCollar.surface g).orientation ι)
    (α β : Fin n → SimpleClosedCurve (𝓡 2) F) (hα : ∀ i t, ι (α i t) = e i (t, -1))
    (hβ : ∀ i t, ι (β i t) = e i (t, 1))
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    {o₂ : ManifoldOrientation I₂ M₂} {φ : M₂ → N.carrier} (hφ : ContMDiff I₂ (𝓡 3) ∞ φ)
    (hφi : Injective φ) (hφo : IsOrientationPreserving o₂ N.orientation φ)
    (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (TraceClosure.closureMap d ∘ Prod.map ι (id : openUnitInterval → openUnitInterval)))
    (hfi : Injective (TraceClosure.closureMap d ∘ Prod.map ι id))
    (hfo : IsOrientationPreserving (Skein.thickeningOrientation oF) N.orientation
      (TraceClosure.closureMap d ∘ Prod.map ι id))
    (hfφ : Disjoint (range (TraceClosure.closureMap d ∘ Prod.map ι id)) (range φ))
    (K : FramedLink I₂ M₂) (hK1 : K.numComponents = 1)
    (hK : ∀ i t, φ (K.curve i t) = d (x₀, Circle.exp (2 * π * t))) :
    ∃ k : ℤ, ∀ (r : ℕ) (a : ℂˣ), 2 ≤ r → IsPrimitiveRoot (a : ℂ) (4 * r) →
      ∀ Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ,
        (∀ (K : FramedLink (𝓡 3) N.carrier) v,
          N.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K)) →
      ∀ (j : ℕ) (t : ℂ), D.IsNormalisedTrace U (j + 1) (2 * r) a t →
        Φ (SkeinModule.union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ
            (List.ofFn fun i : Fin n =>
              aeval (SkeinAlgebra.mk oF ℂ a (β i.rev).flatLift)
                  (Skein.twistPolynomial a r ^ (4 * r - 1)) *
                aeval (SkeinAlgebra.mk oF ℂ a (α i.rev).flatLift)
                  (Skein.twistPolynomial a r)).prod
            (SkeinModule.threadEach o₂ a K fun _ => Chebyshev.S ℂ (j : ℤ))) =
          ((SkeinModule.colourTwist a (j : ℤ) ^ k : ℂˣ) : ℂ) * t *
            Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) := by
  have hdl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ d := d.isLocalDiffeomorph
  have hJ := isTubeSystem hdl d.injective he
  set K₁ := K.map hφ hφi hφo.injective_mfderiv with hK₁
  have hK₁c : ∀ i t, K₁.curve i t = d (x₀, Circle.exp (2 * π * t)) := hK
  obtain ⟨k, hk⟩ := ClosedOrientedManifold.exists_apply_threadEach_bandDipole
    (StandardCollar.surface g) N d hd x₀ e he hpos h0 L hL K₁ hK1 hK₁c
  refine ⟨k, fun r a hr ha Φ hΦ j t ht => ?_⟩
  have hA : IsPrimitiveRoot a (4 * r) := IsPrimitiveRoot.coe_units_iff.1 ha
  let C₀ : FramedLink (𝓡 3) N.carrier :=
    ⟨n + n, _, IsTubeSystem.isFramedLinkBand_straight hJ.isTubeSystem_dipoleTubes
      (c := fun _ => 0) (w := fun _ => 1) fun _ => one_ne_zero⟩
  have hoff : ∀ (M : FramedLink (𝓡 3) N.carrier),
      (∀ p ∈ M.image, ∃ c, p = d (x₀, c)) → Disjoint M.image C₀.image := fun M hM => by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨c, rfl⟩ := hM p hp
    obtain ⟨i, s, hs⟩ := FramedLink.mem_image.1 hp'
    exact notMem_tubeCores d.injective he h0 c (mem_iUnion.2 ⟨i, s, hs⟩)
  have hKC : Disjoint K₁.image C₀.image := hoff _ fun p hp => by
    obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hp
    exact ⟨_, hK₁c i s⟩
  obtain ⟨κ, κ', hκ0, hκ'0, hκ⟩ := Skein.exists_twistedKirbyColour hA hr
    (Nat.cast_ne_zero.2 (by omega))
  have hj := apply_threadEach_dipoleTubes d hd hr ha hΦ hι hfi hf hfo he hpos α β hα hβ hφ hφi
    hφo hfφ hκ C₀ (Equiv.refl _) (fun _ _ => rfl) K (fun _ => Chebyshev.S ℂ (j : ℤ)) hKC
  -- the dipoles alone
  have hnone := apply_threadEach_dipoleTubes d hd hr ha hΦ hι hfi hf hfo he hpos α β hα hβ hφ hφi
    hφo hfφ hκ C₀ (Equiv.refl _) (fun _ _ => rfl) (FramedLink.emptyLink I₂ M₂) (fun i => i.elim0)
    (hoff _ fun p hp => by
      obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hp
      exact i.elim0)
  have hC : SkeinModule.threadEach N.orientation a
      (((FramedLink.emptyLink I₂ M₂).map hφ hφi hφo.injective_mfderiv).union C₀
        (hoff _ fun p hp => by
          obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hp
          exact i.elim0))
      (Fin.append (fun i => i.elim0) fun _ => Skein.levelKirbyColour a (2 * r)) =
      SkeinModule.threadEach N.orientation a C₀ fun _ => Skein.levelKirbyColour a (2 * r) := by
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (SkeinModule.threadEach_of_band_eq
      (o := N.orientation) (A := a) (K := C₀)
      (finCongr (Nat.zero_add _).symm) (fun _ => false) (fun i s => ?_)
      fun _ => Skein.levelKirbyColour a (2 * r))
    · induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i => exact Fin.append_right _ _ _
    · show Fin.append (FramedLink.map (FramedLink.emptyLink I₂ M₂) hφ hφi hφo.injective_mfderiv).band
        C₀.band (finCongr (Nat.zero_add _).symm i) s = C₀.band i s
      rw [show finCongr (Nat.zero_add _).symm i = Fin.natAdd 0 i from Fin.ext (by simp)]
      exact congrFun (Fin.append_right _ _ _) s
  let x : SkeinAlgebra oF ℂ a := (List.ofFn fun i : Fin n =>
    aeval (SkeinAlgebra.mk oF ℂ a (β i.rev).flatLift) (Skein.twistPolynomial a r ^ (4 * r - 1)) *
      aeval (SkeinAlgebra.mk oF ℂ a (α i.rev).flatLift) (Skein.twistPolynomial a r)).prod
  have hz : SkeinModule.threadEach o₂ a (FramedLink.emptyLink I₂ M₂) (fun i => i.elim0) =
      SkeinModule.mk o₂ ℂ a (FramedLink.emptyLink I₂ M₂) :=
    (congrArg (SkeinModule.threadEach o₂ a (FramedLink.emptyLink I₂ M₂))
      (_root_.funext fun i : Fin 0 => i.elim0)).trans (SkeinModule.threadEach_X _)
  have hone : Φ (SkeinModule.union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ x
      (SkeinModule.mk o₂ ℂ a (FramedLink.emptyLink I₂ M₂))) =
      Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) := by
    have hu : ∀ y : SkeinAlgebra oF ℂ a,
        SkeinModule.union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ y
          (SkeinModule.mk o₂ ℂ a (FramedLink.emptyLink I₂ M₂)) =
        TraceClosure.closure d hd ℂ a (SkeinAlgebra.inducedMap ℂ a hι hιi hιo y) := fun y => by
      refine LinearMap.congr_fun (SkeinModule.hom_ext
        (o := Skein.thickeningOrientation oF)
        (g := (SkeinModule.union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ).flip
          (SkeinModule.mk o₂ ℂ a (FramedLink.emptyLink I₂ M₂)))
        (h := (TraceClosure.closure d hd ℂ a).comp
          (SkeinAlgebra.inducedMap ℂ a hι hιi hιo).toLinearMap) fun M => ?_) y
      show SkeinModule.union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ (SkeinModule.mk _ ℂ a M) _ =
        TraceClosure.closure d hd ℂ a
          (SkeinAlgebra.inducedMap ℂ a hι hιi hιo (SkeinAlgebra.mk oF ℂ a M))
      rw [SkeinAlgebra.inducedMap_mk, SkeinModule.union₂_mk]
      refine Eq.trans ?_ (SkeinModule.map_mk _ _ _ _).symm
      refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
      refine ((FramedLink.support_union _ _ _).trans ?_).trans (FramedLink.support_map _ _ _ _).symm
      rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
        show (FramedLink.emptyLink I₂ M₂).support = ∅ by
          simp [FramedLink.support, FramedLink.emptyLink], image_empty, union_empty,
        image_image_tangentMap (fun v _ => (hι.prodMap contMDiff_id).mdifferentiable (by simp) _)
          fun v _ => (TraceClosure.contMDiff_closureMap d).mdifferentiable (by simp) _]
    have hcurve : ∀ (δ : SimpleClosedCurve (𝓡 2) F) (i : Fin n) (s : ℝ),
        (∀ t, ι (δ t) = e i (t, s)) → SkeinAlgebra.inducedMap ℂ a hι hιi hιo
          (SkeinAlgebra.mk oF ℂ a δ.flatLift) =
            SkeinAlgebra.mk _ ℂ a ((he i).levelCurve s).flatLift := fun δ i s hδ =>
      SkeinAlgebra.map_mk_flatLift ℂ a hι hιi hιo δ _ fun t => (hδ t).symm
    rw [hu, map_list_prod, List.map_ofFn]
    refine Eq.trans ?_ (apply_closure_twistProduct hr ha d hd hΦ he)
    refine congrArg (fun l : List _ => Φ (TraceClosure.closure d hd ℂ a l.prod))
      (congrArg List.ofFn (funext fun i => ?_))
    rw [comp_apply, map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply,
      hcurve _ _ _ (hβ i.rev), hcurve _ _ _ (hα i.rev)]
  obtain ⟨h0e, hte⟩ := TraceClosure.isNormalisedTrace_mul_apply_empty hD ht Φ hΦ
  have htf := hk (2 * r) a (by omega) (by rwa [← mul_assoc]) Φ hΦ C₀ (Equiv.refl _)
    (fun _ _ => rfl) hKC j
  have hnone' := (congrArg Φ hC).symm.trans hnone
  have hC₀ : Φ (SkeinModule.threadEach N.orientation a C₀
      fun _ => Skein.levelKirbyColour a (2 * r)) =
      (κ * κ') ^ n * Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) :=
    hnone'.trans (congrArg ((κ * κ') ^ n * ·) ((congrArg (fun z => Φ (SkeinModule.union₂ ℂ a hf hfi
      hfo hφ hφi hφo hfφ x z)) hz).trans hone))
  have htf' := ((congrArg (Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) * ·)
    hj).symm.trans htf).trans (congrArg (fun z => ((SkeinModule.colourTwist a (j : ℤ) ^ k : ℂˣ) : ℂ) *
      (Φ (SkeinModule.threadEach N.orientation a (L.map d.contMDiff d.injective
        fun x => (d.mfderivToContinuousLinearEquiv (by simp) x).injective)
        fun _ => Chebyshev.S ℂ (j : ℤ)) * z)) hC₀)
  rw [Nat.add_sub_cancel] at hte
  rw [← hte] at htf'
  refine mul_left_cancel₀ (mul_ne_zero h0e (pow_ne_zero n (mul_ne_zero hκ0 hκ'0))) ?_
  linear_combination htf'

end Canon.BandDipole

end

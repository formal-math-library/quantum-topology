import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Skein.OpenSurfaceCurve
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.InteriorPush

/-!
# Curves and local diffeomorphisms of surfaces

Curves in the image of an injective local diffeomorphism come from curves of the source, smoothly
in families. Velocities are carried by the differential, so transversality is kept both ways, and
so are positive sides where the map preserves orientation.

## Main results

* `Canon.SimpleClosedCurve.exists_family_preimage`, `Canon.SimpleClosedCurve.exists_preimage`;
* `Canon.SimpleClosedCurve.isTransverse_iff_of_bijective_mfderiv`;
* `Canon.SimpleClosedCurve.isPositiveSide_iff_of_isOrientationPreserving`.
-/

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.SimpleClosedCurve

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {f : M → N}

/-- An isotopy whose curves lie in the image of an injective local diffeomorphism comes from an
isotopy in the source. -/
theorem exists_family_preimage (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hi : Injective f)
    {Φ : ℝ → SimpleClosedCurve (𝓡 2) N}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ fun p : ℝ × ℝ => Φ p.1 p.2)
    (h : ∀ s, (Φ s).range ⊆ Set.range f) :
    ∃ Ψ : ℝ → SimpleClosedCurve (𝓡 2) M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) ∧
      ∀ s t, f (Ψ s t) = Φ s t := by
  have : Nonempty M := ⟨(h 0 (mem_range_self 0)).choose⟩
  let W : Opens N := ⟨Set.range f, hf.isOpen_range⟩
  let q : M → W := fun y => ⟨f y, mem_range_self y⟩
  have hq : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q := fun y =>
    (W.isLocalDiffeomorph_val (q y)).of_comp
      (IsInducing.subtypeVal.continuousAt_iff.2 (hf y).contMDiffAt.continuousAt) (hf y)
  let D := hq.diffeomorphOfBijective ⟨fun a b hab => hi (congrArg Subtype.val hab),
    fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  choose κ hκ using fun s => exists_curve_restrict W (Φ s) fun t => h s (mem_range_self t)
  refine ⟨fun s => (κ s).map D.symm.contMDiff D.symm.injective fun w =>
    ((D.symm.isLocalDiffeomorph w).mfderivToContinuousLinearEquiv (by simp)).injective, ?_,
    fun s t => (congrArg Subtype.val (D.apply_symm_apply (κ s t))).trans (hκ s t)⟩
  exact D.symm.contMDiff.comp
    ((ContMDiff.subtypeVal_comp_iff W _).1 (hΦ.congr fun p => hκ p.1 p.2))

/-- A curve in the image of an injective local diffeomorphism comes from a curve of the source. -/
theorem exists_preimage (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hi : Injective f)
    (γ : SimpleClosedCurve (𝓡 2) N) (h : γ.range ⊆ Set.range f) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) M, ∀ t, f (γ' t) = γ t := by
  obtain ⟨Ψ, -, hΨ⟩ := exists_family_preimage hf hi (Φ := fun _ => γ)
    (γ.contMDiff_toFun.comp contMDiff_snd) fun _ => h
  exact ⟨Ψ 0, hΨ 0⟩

/-- The image of a curve has the image of its points. -/
theorem range_eq_image {γ : SimpleClosedCurve (𝓡 2) M} {γ' : SimpleClosedCurve (𝓡 2) N}
    (h : ∀ t, γ' t = f (γ t)) : γ'.range = f '' γ.range := by
  rw [range, range, ← range_comp]
  exact congrArg Set.range (funext h)

/-- The differential carries the velocity of a curve to that of its image. -/
theorem velocity_eq_mfderiv {γ : SimpleClosedCurve (𝓡 2) M} {γ' : SimpleClosedCurve (𝓡 2) N}
    (hf : MDifferentiable (𝓡 2) (𝓡 2) f) (h : ∀ t, γ' t = f (γ t)) (t : ℝ) :
    γ'.velocity t = mfderiv (𝓡 2) (𝓡 2) f (γ t) (γ.velocity t) := by
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ'.toFun t (1 : ℝ) = _
  rw [funext h, show (fun u => f (γ u)) = f ∘ γ.toFun from rfl, mfderiv_comp t (hf _)
    (γ.contMDiff_toFun.mdifferentiableAt (by simp))]
  rfl

/-- Transversality is kept both ways by an injective map with bijective differentials. -/
theorem isTransverse_iff_of_bijective_mfderiv {γ δ : SimpleClosedCurve (𝓡 2) M}
    {γ' δ' : SimpleClosedCurve (𝓡 2) N} (hf : MDifferentiable (𝓡 2) (𝓡 2) f) (hi : Injective f)
    (hb : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) f x)) (hγ : ∀ t, γ' t = f (γ t))
    (hδ : ∀ t, δ' t = f (δ t)) : γ'.IsTransverse δ' ↔ γ.IsTransverse δ := by
  refine forall₂_congr fun s t => ?_
  rw [hγ, hδ, hi.eq_iff]
  refine imp_congr_right fun hst => ?_
  rw [velocity_eq_mfderiv hf hγ, velocity_eq_mfderiv hf hδ, ← hst]
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) f (γ s)
  change Submodule.span ℝ {D (γ.velocity s), D (δ.velocity t)} = ⊤ ↔ _
  rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image]
  conv_lhs => rhs; rw [← LinearMap.range_eq_top.2 (show Surjective D.toLinearMap from (hb _).2),
    ← Submodule.map_top]
  exact (Submodule.map_injective_of_injective (hb _).1).eq_iff

variable [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ N]

/-- An orientation preserving map keeps positive sides both ways. -/
theorem isPositiveSide_iff_of_isOrientationPreserving {γ : SimpleClosedCurve (𝓡 2) M}
    {γ' : SimpleClosedCurve (𝓡 2) N} {o : ManifoldOrientation (𝓡 2) M}
    {o' : ManifoldOrientation (𝓡 2) N}
    {p : Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ)))}
    (hf : MDifferentiable (𝓡 2) (𝓡 2) f) (ho : IsOrientationPreserving o o' f)
    (hγ : ∀ t, γ' t = f (γ t)) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    γ'.IsPositiveSide o' p t (mfderiv (𝓡 2) (𝓡 2) f (γ t) v) ↔ γ.IsPositiveSide o p t v := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) f (γ t)
  set D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := L.toLinearMap
  have hD : PreservesOrientation D (o.orient (γ t)) (o'.orient (f (γ t))) := ho (γ t)
  have hv : γ'.velocity t = L (γ.velocity t) := velocity_eq_mfderiv hf hγ t
  have hfl : (γ'.frameLinear t (L v)).toLinearMap = D ∘ₗ (γ.frameLinear t v).toLinearMap :=
    LinearMap.ext fun z => by
      show γ'.frameLinear t (L v) z = L (γ.frameLinear t v z)
      rw [frameLinear_apply, frameLinear_apply, hv, map_add, map_smul, map_smul]
  show γ'.IsPositiveSide o' p t (L v) ↔ _
  unfold IsPositiveSide
  rw [hfl, hγ]
  refine ⟨fun h => ?_, fun h => h.comp hD⟩
  let e := LinearEquiv.ofBijective D hD.bijective
  have := h.comp (hD.symm (B := e.symm.toLinearMap) fun y => e.apply_symm_apply y)
  rwa [← LinearMap.comp_assoc, show e.symm.toLinearMap ∘ₗ D = LinearMap.id from
    LinearMap.ext fun z => e.symm_apply_apply z, LinearMap.id_comp] at this

end Canon.SimpleClosedCurve

end

/-
The isometry of metrized lines that a map of principal bundles over closed oriented manifolds
induces.
-/
import Canon.Bordism.FundamentalClass
import Canon.FiniteGauge.BundleMap
import Canon.FiniteGauge.MetrizedLine
import Canon.Lemmas.FiniteGauge.MetrizedLine
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The isometry of lines of a map of bundles

Let `E` be a universal principal `Γ`-bundle over a space `B` and `α` a cocycle of `B` of degree
`d + 1` with values in the circle group.  Every principal `Γ`-bundle `Q` over a closed oriented
manifold of dimension `d` has a metrized line `L_Q`, whose elements are functions of a classifying
map of `Q` and of a fundamental cycle of the manifold.  A map of bundles over an
orientation-preserving diffeomorphism carries classifying maps and fundamental cycles of the one
bundle to those of the other, and so induces an isometry of the lines.

## Main definitions

* `Published2.FiniteGauge.lineMap`: the isometry `L_{Q'} → L_Q` of a map of bundles `Q' → Q`.
-/

universe v

open AlgebraicTopology BordismB FiniteGauge.PrincipalBundleB
open scoped Manifold ContDiff

noncomputable section

namespace Published2.FiniteGauge

open _root_.FiniteGauge

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B} {d : ℕ}
  {Y' Y : ClosedOrientedManifold d} {Q' : PrincipalBundleB Γ Y'.carrier}
  {Q : PrincipalBundleB Γ Y.carrier}

/-- The classifying map `f ∘ ψ` of `Q'` that a classifying map `f` of `Q` and a map of bundles
`ψ` from `Q'` to `Q` over the diffeomorphism `ψb` of the bases give. -/
def compClassifyingMap (ψb : Y'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier) (ψ : ContinuousBundleMap Q' Q)
    (hψ : ∀ q, Q.proj (ψ.toFun q) = ψb (Q'.proj q)) (f : ClassifyingMap E Q) :
    ClassifyingMap E Q' :=
  ⟨(f.toMap.comp ⟨ψ.toFun, ψ.continuous_toFun⟩, f.base.comp ⟨ψb, ψb.continuous⟩),
    fun g q => (congrArg f.toMap (ψ.map_smul' g q)).trans (f.map_smul g _),
    fun q => (f.proj_toMap _).trans (congrArg f.base (hψ q))⟩

/-- The fundamental cycle of `Y'` that a fundamental cycle `y` of `Y` and an orientation-preserving
diffeomorphism `ψb` from `Y'` to `Y` give: the image of `y` under the inverse of `ψb`. -/
def pullCycle (ψb : Y'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hψb : Y'.orientation.Preserves Y.orientation ψb) (y : FundamentalCycle Y) :
    FundamentalCycle Y' :=
  ⟨y.push ⟨ψb.symm, ψb.symm.continuous⟩,
    y.isFundamentalCycle.push_diffeomorph ψb.symm
      (hψb.of_inverse ψb.apply_symm_apply (ψb.contMDiff.mdifferentiable (by simp))
        (ψb.symm.contMDiff.mdifferentiable (by simp)))⟩

variable [ContractibleSpace E.TotalSpace] {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}

/-- The function `(f, y) ↦ l (f ∘ ψ) (ψ̄⁻¹_* y)` that an element `l` of the line of `Q'` gives is an
element of the line of `Q`. -/
theorem comp_mem_classifyingLine (ψb : Y'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hψb : Y'.orientation.Preserves Y.orientation ψb) (ψ : ContinuousBundleMap Q' Q)
    (hψ : ∀ q, Q.proj (ψ.toFun q) = ψb (Q'.proj q)) (l : metrizedLine E α hα Q') :
    (fun f y => l (compClassifyingMap ψb ψ hψ f) (pullCycle ψb hψb y)) ∈
      classifyingLine E α Q := by
  refine ⟨fun f y y' a => ?_, fun f f' h y y' x => ?_⟩
  · have ha : singularChainBoundary Y'.carrier (d + 1)
        (singularChainPush (d + 1) ⟨ψb.symm, ψb.symm.continuous⟩ a.chain) =
        (pullCycle ψb hψb y').chain - (pullCycle ψb hψb y).chain := by
      rw [singularChainBoundary_singularChainPush]
      change singularChainPush d _ (singularChainBoundary Y.carrier (d + 1) a.chain) = _
      rw [a.boundary_eq, map_sub]
      rfl
    have e : (compClassifyingMap ψb ψ hψ f).base.comp ⟨ψb.symm, ψb.symm.continuous⟩ = f.base :=
      ContinuousMap.ext fun p => congrArg f.base (ψb.apply_symm_apply p)
    refine (metrizedLine.apply_eq l _ ⟨_, ha⟩).trans (congrArg (fun c : Circle => (c : ℂ) * _) ?_)
    rw [chainPhase_singularCochainMap, chainPhase_singularCochainMap, ← singularChainPush_comp, e]
  · let k : C(unitInterval × Y.carrier, unitInterval × Y'.carrier) :=
      (ContinuousMap.id unitInterval).prodMap ⟨ψb.symm, ψb.symm.continuous⟩
    let h' : ClassifyingHomotopy (compClassifyingMap ψb ψ hψ f) (compClassifyingMap ψb ψ hψ f') :=
      ⟨(h.toMap.comp ((ContinuousMap.id unitInterval).prodMap ⟨ψ.toFun, ψ.continuous_toFun⟩),
          h.base.comp ((ContinuousMap.id unitInterval).prodMap ⟨ψb, ψb.continuous⟩)),
        fun q => h.map_zero _, fun q => h.map_one _,
        fun g t q => (congrArg (fun p => h.toMap (t, p)) (ψ.map_smul' g q)).trans
          (h.map_smul g t _),
        fun t q => (h.proj_toMap t _).trans (congrArg (fun p => h.base (t, p)) (hψ q))⟩
    have hx : singularChainBoundary (unitInterval × Y'.carrier) (d + 1)
        (singularChainPush (d + 1) k x.chain) =
        (pullCycle ψb hψb y').push ((ContinuousMap.const Y'.carrier (1 : unitInterval)).prodMk
            (ContinuousMap.id Y'.carrier)) -
          (pullCycle ψb hψb y).push ((ContinuousMap.const Y'.carrier (0 : unitInterval)).prodMk
            (ContinuousMap.id Y'.carrier)) := by
      rw [singularChainBoundary_singularChainPush]
      change singularChainPush d k
        (singularChainBoundary (unitInterval × Y.carrier) (d + 1) x.chain) = _
      rw [x.boundary_eq]
      change singularChainPush d k (singularChainPush d _ y'.chain -
          singularChainPush d _ y.chain) =
        singularChainPush d _ (singularChainPush d _ y'.chain) -
          singularChainPush d _ (singularChainPush d _ y.chain)
      simp only [map_sub, ← singularChainPush_comp]
      rfl
    have e : h'.base.comp k = h.base := ContinuousMap.ext fun p =>
      congrArg (fun q => h.base (p.1, q)) (ψb.apply_symm_apply p.2)
    refine (metrizedLine.apply_eq_of_homotopy l h' ⟨_, hx⟩).trans
      (congrArg (fun c : Circle => (c : ℂ) * _) ?_)
    rw [chainPhase_singularCochainMap, chainPhase_singularCochainMap, ← singularChainPush_comp, e]

/-- **The isometry `ψ_* : L_{Q'} → L_Q` of a map of bundles** `ψ` from a principal `Γ`-bundle `Q'`
over a closed oriented manifold `Y'` to a principal `Γ`-bundle `Q` over a closed oriented manifold
`Y`, which covers an orientation-preserving diffeomorphism `ψ̄` from `Y'` to `Y`.

An element `l` of the line `L_{Q'}` is a complex function of a classifying map of `Q'` and of a
fundamental cycle of `Y'`.  Its image is the function of a classifying map `f` of `Q` and of a
fundamental cycle `y` of `Y` with

`(ψ_* l) f y = l (f ∘ ψ) (ψ̄⁻¹_* y)`.

So `ψ_*` is the identity of `ℂ` in the trivialisations of `L_{Q'}` and `L_Q` that a classifying map
`f'` and a fundamental cycle `y'` of the source and the induced `f' ∘ ψ⁻¹` and `ψ̄_* y'` give.

See more: freed-quinn-finite-gauge-group p.7
See more: freed-quinn-finite-gauge-group p.8
Convention: the cocycle lives on the base of a universal bundle `E`; bundles and their maps are topological, the diffeomorphism of the bases is part of the data, and `Γ` may be infinite. -/
def lineMap (ψb : Y'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hψb : Y'.orientation.Preserves Y.orientation ψb) (ψ : ContinuousBundleMap Q' Q)
    (hψ : ∀ q, Q.proj (ψ.toFun q) = ψb (Q'.proj q)) :
    metrizedLine E α hα Q' ≃ₗᵢ[ℂ] metrizedLine E α hα Q :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun l =>
        (⟨fun f y => l (compClassifyingMap ψb ψ hψ f) (pullCycle ψb hψb y),
          comp_mem_classifyingLine ψb hψb ψ hψ l⟩ : classifyingLine E α Q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun l => by
        obtain ⟨f⟩ := ClassifyingMap.nonempty E Q
        obtain ⟨y⟩ := FundamentalCycle.nonempty Y
        exact (metrizedLine.norm_eq _ f y).trans (metrizedLine.norm_eq l _ _).symm }
    fun l => by
      obtain ⟨f⟩ := ClassifyingMap.nonempty E Q
      obtain ⟨y⟩ := FundamentalCycle.nonempty Y
      obtain ⟨l', hl'⟩ := metrizedLine.exists_apply_eq_of (hα := hα)
        (compClassifyingMap ψb ψ hψ f) (pullCycle ψb hψb y) (l f y)
      refine ⟨l', (metrizedLine.evalEquiv (α := α) (hα := hα) f y).injective ?_⟩
      exact hl'

end Published2.FiniteGauge

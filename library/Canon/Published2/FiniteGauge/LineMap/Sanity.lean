/-
Tests for the isometry of metrized lines that a map of principal bundles induces.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.ClassicalTheory
import Canon.Lemmas.Bordism.PointFundamentalCycle
import Canon.Lemmas.Checks.FiniteGauge.UniversalLine
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.BundleMap
import Canon.Lemmas.FiniteGauge.UniversalBundle
import Canon.Lemmas.Triangulation.LensSpace
import Canon.Published2.FiniteGauge.LineMap

/-!
# Tests for `Published2.FiniteGauge.lineMap`

* The construction of the source: a classifying map and a fundamental cycle of the source and the
  ones that they induce on the target give two trivialisations, in which the isometry is the
  identity; this determines it.
* Functoriality: the identity acts as the identity and a composite as the composite.
* On a closed oriented surface, for maps over the identity, it is the action of the bundle
  isomorphisms in the hermitian line bundle `FiniteGauge.lineBundle` of a group cocycle.
* It agrees with the map of lines of classical Dijkgraaf–Witten theory.
* Values: it keeps the constants, which are the elements of the line of the zero cocycle; over the
  positive point, for the cocycle of a character `χ` of the group, the translation by a central
  element `g` acts by `(χ g)⁻¹`, so an automorphism of a bundle can move the elements of its line.
-/

namespace Published2.FiniteGauge.LineMapSanity

universe v

open AlgebraicTopology BordismB CategoryTheory FiniteGauge.PrincipalBundleB groupCohomology
open _root_.FiniteGauge
open scoped Manifold ContDiff

section General

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {d : ℕ} {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}
  {Y₀ Y₁ Y₂ : ClosedOrientedManifold d} {Q₀ : PrincipalBundleB Γ Y₀.carrier}
  {Q₁ : PrincipalBundleB Γ Y₁.carrier} {Q₂ : PrincipalBundleB Γ Y₂.carrier}

/-- The construction of the isometry.  If the classifying map `f'` of the source is the composite
of the classifying map `f` of the target with the map of bundles, and the fundamental cycle `y` of
the target is the image of the fundamental cycle `y'` of the source, then the image of `l` has at
`f`, `y` the value that `l` has at `f'`, `y'`. -/
theorem lineMap_apply (ψb : Y₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hψb : Y₀.orientation.Preserves Y₁.orientation ψb) (ψ : ContinuousBundleMap Q₀ Q₁)
    (hψ : ∀ q, Q₁.proj (ψ.toFun q) = ψb (Q₀.proj q)) (l : metrizedLine E α hα Q₀)
    (f' : ClassifyingMap E Q₀) (f : ClassifyingMap E Q₁)
    (hf : ∀ q, f'.toMap q = f.toMap (ψ.toFun q)) (y' : FundamentalCycle Y₀)
    (y : FundamentalCycle Y₁)
    (hy : y.chain = y'.push ⟨ψb, ψb.continuous⟩) :
    lineMap ψb hψb ψ hψ l f y = l f' y' := by
  obtain rfl : f' = compClassifyingMap ψb ψ hψ f := ClassifyingMap.ext_toMap hf
  have h : pullCycle ψb hψb y = y' := by
    obtain ⟨z', hz'⟩ := y'
    obtain ⟨z, hz⟩ := y
    obtain rfl : z = singularChainPush d ⟨ψb, ψb.continuous⟩ z' := hy
    have e : singularChainPush d ⟨ψb.symm, ψb.symm.continuous⟩
        (singularChainPush d ⟨ψb, ψb.continuous⟩ z') = z' := by
      rw [← singularChainPush_comp]
      convert singularChainPush_id' d z'
      exact ContinuousMap.ext fun p => ψb.symm_apply_apply p
    unfold pullCycle
    congr 1
  subst h
  rfl

/-- The isometry does not depend on the choices and is determined by them: a map of the lines
which is the identity in the trivialisations of one classifying map of the source, one fundamental
cycle of the source and the ones that they induce on the target is the isometry `lineMap`. -/
theorem eq_lineMap (ψb : Y₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hψb : Y₀.orientation.Preserves Y₁.orientation ψb) (ψ : ContinuousBundleMap Q₀ Q₁)
    (hψ : ∀ q, Q₁.proj (ψ.toFun q) = ψb (Q₀.proj q))
    (F : metrizedLine E α hα Q₀ → metrizedLine E α hα Q₁) (f' : ClassifyingMap E Q₀)
    (f : ClassifyingMap E Q₁) (hf : ∀ q, f'.toMap q = f.toMap (ψ.toFun q))
    (y' : FundamentalCycle Y₀) (y : FundamentalCycle Y₁)
    (hy : y.chain = y'.push ⟨ψb, ψb.continuous⟩) (hF : ∀ l, F l f y = l f' y') :
    F = lineMap ψb hψb ψ hψ := by
  funext l
  refine (metrizedLine.evalEquiv (α := α) (hα := hα) f y).injective ?_
  exact (hF l).trans (lineMap_apply ψb hψb ψ hψ l f' f hf y' y hy).symm

/-- The identity of a bundle acts as the identity of its line. -/
theorem lineMap_id (l : metrizedLine E α hα Q₀) :
    lineMap (Diffeomorph.refl (𝓡 d) Y₀.carrier ∞) (Manifold.Orientation.Preserves.id _)
      ⟨id, continuous_id, fun _ _ => rfl⟩ (fun _ => rfl) l = l := by
  refine metrizedLine.ext fun f y => ?_
  exact lineMap_apply _ _ _ _ l f f (fun _ => rfl) y y (singularChainPush_id' d y.chain).symm

/-- A composite of maps of bundles acts as the composite of the isometries. -/
theorem lineMap_comp (a : Y₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (ha : Y₀.orientation.Preserves Y₁.orientation a) (φ : ContinuousBundleMap Q₀ Q₁)
    (hφ : ∀ q, Q₁.proj (φ.toFun q) = a (Q₀.proj q))
    (b : Y₁.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₂.carrier)
    (hb : Y₁.orientation.Preserves Y₂.orientation b) (χ : ContinuousBundleMap Q₁ Q₂)
    (hχ : ∀ q, Q₂.proj (χ.toFun q) = b (Q₁.proj q))
    (hab : Y₀.orientation.Preserves Y₂.orientation (a.trans b)) (l : metrizedLine E α hα Q₀) :
    lineMap (a.trans b) hab (φ.comp χ) (fun q => (hχ _).trans (congrArg b (hφ q))) l =
      lineMap b hb χ hχ (lineMap a ha φ hφ l) := by
  refine metrizedLine.ext fun f y => ?_
  refine lineMap_apply _ _ _ _ l (compClassifyingMap a φ hφ (compClassifyingMap b χ hχ f)) f
    (fun _ => rfl) (pullCycle a ha (pullCycle b hb y)) y ?_
  change y.chain = singularChainPush d _ (singularChainPush d _ (singularChainPush d _ y.chain))
  rw [← singularChainPush_comp, ← singularChainPush_comp]
  refine (singularChainPush_id' d y.chain).symm.trans (congrArg (singularChainPush d · y.chain) ?_)
  exact ContinuousMap.ext fun p => ((congrArg b (a.apply_symm_apply (b.symm p))).trans
    (b.apply_symm_apply p)).symm

/-- For a morphism of bundles over one base the isometry is the one of the library's line bundle
of a universal bundle: it precomposes the classifying maps with the morphism. -/
theorem lineMap_hom_apply {P Q : PrincipalBundleB Γ Y₀.carrier} (φ : P ⟶ Q)
    (l : metrizedLine E α hα P) :
    lineMap (Diffeomorph.refl (𝓡 d) Y₀.carrier ∞) (Manifold.Orientation.Preserves.id _)
      φ.toContinuousBundleMap φ.proj_toFun l = Checks.GaugeTheory.universalLineMap φ l := by
  refine metrizedLine.ext fun f y => ?_
  exact lineMap_apply _ _ _ _ l (Checks.GaugeTheory.precomp φ f) f (fun _ => rfl) y y
    (singularChainPush_id' d y.chain).symm

/-- The isometry is the map of the lines of classical Dijkgraaf–Witten theory, which is given for
cocycles with values in all invertible complex numbers: the two send functions with the same values
to functions with the same values. -/
theorem classicalLineMap_apply (ψb : Y₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hψb : Y₀.orientation.Preserves Y₁.orientation ψb) (ψ : ContinuousBundleMap Q₀ Q₁)
    (hψ : ∀ q, Q₁.proj (ψ.toFun q) = ψb (Q₀.proj q)) (l : metrizedLine E α hα Q₀)
    (hα' : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) (mapCoeff Circle.toUnits α) = 0)
    (k : DijkgraafWitten.classicalLine E (mapCoeff Circle.toUnits α) hα' Q₀)
    (hk : ∀ f y, k.1 f y = l f y) (f : ClassifyingMap E Q₁) (y : FundamentalCycle Y₁) :
    (DijkgraafWitten.classicalLineMap E _ hα' ψb hψb ψ hψ k).1 f y = lineMap ψb hψb ψ hψ l f y :=
  hk _ _

end General

section Surface

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {Y : ClosedOrientedManifold 2}

/-- On a closed oriented surface the isometries are the action of the bundle isomorphisms on the
hermitian line bundle of a group cocycle.  If the cocycle `α` of the base of the universal bundle
represents the class of the group cocycle `c`, there are unitary isomorphisms `e` from the metrized
lines to the lines of `FiniteGauge.lineBundle` which carry the one action to the other. -/
theorem exists_lineBundle_equiv {c : Γ → Γ → Γ → Circle} (hc : IsMulCocycle₃B c)
    (y₀ : FundamentalCycle Y) (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) 2)
    {α : singularCochain B (Additive Circle) 3}
    (hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0)
    (hβ : α = E.transportCochain T (fun g : Fin 3 → Γ => c (g 0) (g 1) (g 2)) +
      singularCoboundary ℤ B (Additive Circle) 2 β) :
    ∃ e : ∀ Q : PrincipalBundleB Γ Y.carrier,
        metrizedLine E α hα Q ≃ₗᵢ[ℂ] (lineBundle c hc y₀).obj Q,
      ∀ {P Q : PrincipalBundleB Γ Y.carrier} (φ : P ⟶ Q) (l : metrizedLine E α hα P),
        e Q (lineMap (Diffeomorph.refl (𝓡 2) Y.carrier ∞) (Manifold.Orientation.Preserves.id _)
          φ.toContinuousBundleMap φ.proj_toFun l) = (lineBundle c hc y₀).map φ (e P l) := by
  let i := Checks.GaugeTheory.lineBundleIso hα hc y₀ T β hβ
  refine ⟨fun Q => i.hom.app Q, fun {P Q} φ l => ?_⟩
  rw [lineMap_hom_apply]
  exact DFunLike.congr_fun (F := metrizedLine E α hα P ≃ₗᵢ[ℂ] (lineBundle c hc y₀).obj Q)
    (i.hom.naturality φ) l

end Surface

section Values

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace]

/-- The elements of the lines of the zero cocycle are constants, and the isometry keeps the
constant. -/
theorem lineMap_zero_apply {d : ℕ} {Y₀ Y₁ : ClosedOrientedManifold d}
    {Q₀ : PrincipalBundleB Γ Y₀.carrier} {Q₁ : PrincipalBundleB Γ Y₁.carrier}
    (ψb : Y₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hψb : Y₀.orientation.Preserves Y₁.orientation ψb) (ψ : ContinuousBundleMap Q₀ Q₁)
    (hψ : ∀ q, Q₁.proj (ψ.toFun q) = ψb (Q₀.proj q))
    (l : metrizedLine E (0 : singularCochain B (Additive Circle) (d + 1)) (map_zero _) Q₀)
    (f' : ClassifyingMap E Q₀) (y' : FundamentalCycle Y₀) (f : ClassifyingMap E Q₁)
    (y : FundamentalCycle Y₁) : lineMap ψb hψb ψ hψ l f y = l f' y' :=
  metrizedLine.apply_eq_apply_of_zero l f' _ y' _

/-- Over the positive point, for the cocycle of a character `χ` of the group on the base of a
universal bundle, the translation of a bundle by a central element `g` acts on its line by the
scalar `(χ g)⁻¹`. -/
theorem lineMap_translation (T : ∀ b, E.proj ⁻¹' {b}) (χ : Γ →* Circle)
    (hα : singularCoboundary ℤ B (Additive Circle) (0 + 1)
      (E.transportCochain T fun g : Fin 1 → Γ => χ (g 0)) = 0)
    (g : Γ) (hg : ∀ a, g * a = a * g) {R : PrincipalBundleB Γ point.carrier}
    (l : metrizedLine E (E.transportCochain T fun g : Fin 1 → Γ => χ (g 0)) hα R) :
    lineMap (Diffeomorph.refl (𝓡 0) point.carrier ∞) (Manifold.Orientation.Preserves.id _)
        ⟨fun q => MulOpposite.op g • q, R.isQuotientCoveringMap.continuous_const_smul _,
          fun a q => by
            rw [smul_smul, smul_smul]
            exact congrArg (· • q) (MulOpposite.unop_injective (hg _).symm)⟩
        (fun q => R.isQuotientCoveringMap.map_smul _) l =
      ((χ g)⁻¹ : Circle) • l := by
  let φ : R ⟶ R :=
    { toFun := fun q => MulOpposite.op g • q
      continuous_toFun := R.isQuotientCoveringMap.continuous_const_smul _
      map_smul' := fun a q => by
        rw [smul_smul, smul_smul]
        exact congrArg (· • q) (MulOpposite.unop_injective (hg _).symm)
      proj_toFun := fun q => R.isQuotientCoveringMap.map_smul _ }
  have hχ : IsMulCocycleOf (1 : Γ →* MulAut Circle) fun a : Fin 1 → Γ => χ (a 0) :=
    (isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul
  let i := Checks.GaugeTheory.universalLineBundleIso point hα hχ T 0 (by rw [map_zero, add_zero])
  let e : metrizedLine E _ hα R ≃ₗᵢ[ℂ] nerveBundleLine _ hχ R := i.hom.app R
  refine (lineMap_hom_apply φ l).trans (e.injective ?_)
  have h : e (Checks.GaugeTheory.universalLineMap φ l) = nerveBundleLine.map φ (e l) :=
    DFunLike.congr_fun (F := metrizedLine E _ hα R ≃ₗᵢ[ℂ] nerveBundleLine _ hχ R)
      (i.hom.naturality φ) l
  have hd (S : ∀ x, R.proj ⁻¹' {x}) (x) : R.gaugeDiff S ((inv φ).mapPoints S) x = g⁻¹ := by
    rw [R.gaugeDiff_eq_iff, MulOpposite.op_inv, inv_smul_eq_iff]
    exact (congrArg (fun k : R ⟶ R => k.toFun (S _)) (IsIso.inv_hom_id φ)).symm
  refine h.trans (nerveBundleLine.ext fun S y => ?_)
  refine (nerveBundleLine.apply_points_point χ (e l) S _ y).trans ?_
  refine (congrArg (fun k => (χ k : ℂ) * e l S y) (hd S _)).trans ?_
  rw [map_inv]
  exact (congrArg (fun m : nerveBundleLine _ hχ R => m S y) (map_smul e (_ : ℂ) l)).symm

/-- Automorphisms of a bundle can move the elements of its line: this happens for a universal bundle
of the group of order three, a cocycle of degree one of its base and a bundle over the positive
point. -/
theorem exists_lineMap_ne :
    ∃ (B : Type) (_ : TopologicalSpace B)
      (E : FiniteGauge.PrincipalBundleB (Multiplicative (ZMod 3)) B)
      (_ : ContractibleSpace E.TotalSpace) (α : singularCochain B (Additive Circle) (0 + 1))
      (hα : singularCoboundary ℤ B (Additive Circle) (0 + 1) α = 0)
      (R : FiniteGauge.PrincipalBundleB (Multiplicative (ZMod 3)) point.carrier)
      (ψ : ContinuousBundleMap R R) (hψ : ∀ q, R.proj (ψ.toFun q) = R.proj q)
      (l : metrizedLine E α hα R),
      lineMap (Diffeomorph.refl (𝓡 0) point.carrier ∞) (Manifold.Orientation.Preserves.id _)
        ψ hψ l ≠ l := by
  obtain ⟨B, _, E, hE⟩ := exists_contractibleSpace_totalSpace (Multiplicative (ZMod 3))
  obtain ⟨T⟩ := E.nonempty_points
  obtain ⟨R⟩ := (inferInstance :
    Nonempty (FiniteGauge.PrincipalBundleB (Multiplicative (ZMod 3)) point.carrier))
  let χ : Multiplicative (ZMod 3) →* Circle := AddChar.toMonoidHom ZMod.toCircle
  have hα : singularCoboundary ℤ B (Additive Circle) (0 + 1)
      (E.transportCochain T fun g : Fin 1 → _ => χ (g 0)) = 0 :=
    mem_singularCocycles_iff.1 (E.transportCochain_mem_singularCocycles T
      ((isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul))
  obtain ⟨f⟩ := ClassifyingMap.nonempty E R
  obtain ⟨y⟩ := FundamentalCycle.nonempty point
  obtain ⟨l, hl⟩ := metrizedLine.exists_apply_eq_of (E := E) (hα := hα) f y 1
  refine ⟨B, _, E, hE, _, hα, R, _, _, l, ne_of_eq_of_ne
    (lineMap_translation T χ hα (Multiplicative.ofAdd 1) (fun _ => mul_comm _ _) l) fun h => ?_⟩
  have h1 : (((χ (Multiplicative.ofAdd 1))⁻¹ : Circle) : ℂ) * l f y = l f y :=
    congrArg (fun m : metrizedLine E _ hα R => m f y) h
  rw [hl, mul_one] at h1
  exact LensThreeOne.toCircle_one_ne_one (inv_eq_one.1 (Circle.ext h1))

end Values

end Published2.FiniteGauge.LineMapSanity

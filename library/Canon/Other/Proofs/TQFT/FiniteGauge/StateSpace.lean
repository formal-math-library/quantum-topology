import Canon.Other.Proofs.Manifold.FundamentalCycle
import Canon.Other.Proofs.TQFT.FiniteGauge.Action
import Canon.Other.Proofs.TQFT.FiniteGauge.PartitionFunction
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi

/-!
# The state space of twisted Dijkgraaf–Witten theory

A cocycle of degree `n + 1` on the gauge group gives every bundle over a closed oriented
`n`-manifold a metrized line, by the invariant section construction over the possible classifying
labellings and fundamental cycles. The state space is the inner product space of invariant sections
of these lines, `L²` of the classes of bundles.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace Canon.FiniteGauge

variable {G : Type} [Group G] {n : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I 1 Y]

namespace PrincipalBundle

variable (P : PrincipalBundle G Y) (o : ManifoldOrientation I Y) (n)

/-- The choices that trivialise the line of a bundle: an equivariant labelling, standing for a
classifying map, and a cycle representing the fundamental class.


-/
structure LineChoice where
  /-- The classifying labelling. -/
  label : P.TotalSpace → G
  /-- The labelling is equivariant. -/
  isLabelling : P.IsLabelling label
  /-- The cycle representing the fundamental class. -/
  cycle : singularChains Y n
  /-- The cycle is a fundamental cycle. -/
  isFundamentalCycle : IsFundamentalCycle o cycle

variable {n o}

/-- The factor from the choice `t` to the choice `t'` along a chain `a` with
`t'.cycle = t.cycle + ∂a`: the cocycle on `a` times the cocycle on the prism from `t.label` to
`t'.label` over `t'.cycle`. -/
def transitionFactor (f : CircleCochain G (n + 1)) (t t' : P.LineChoice n o)
    (a : singularChains Y (n + 1)) : ℂ :=
  (Additive.toMul (P.pullbackEval f t.label a +
    evalChain (P.labellingPrism f t.label t'.label) t'.cycle) : Circle)

/-- The functions of the choices that are invariant under all transition factors. -/
def lineSections (o : ManifoldOrientation I Y) (f : CircleCochain G (n + 1)) :
    Submodule ℂ (P.LineChoice n o → ℂ) where
  carrier := {s | ∀ (t t' : P.LineChoice n o) (a : singularChains Y (n + 1)),
    t'.cycle = t.cycle + singularBoundary Y n a → s t' = P.transitionFactor f t t' a * s t}
  add_mem' h h' t t' a e := by
    simp only [Pi.add_apply, h t t' a e, h' t t' a e, mul_add]
  zero_mem' t t' a _ := by simp
  smul_mem' r s h t t' a e := by
    simp only [Pi.smul_apply, smul_eq_mul, h t t' a e]
    ring

/-- The inner product of two functions of the choices read at the choice `t`. -/
def choiceForm (t : P.LineChoice n o) :
    (P.LineChoice n o → ℂ) →ₗ⋆[ℂ] (P.LineChoice n o → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun s s' ↦ starRingEnd ℂ (s t) * s' t)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])

open scoped Classical in
/-- The transgression line of a bundle over a closed oriented `n`-manifold for a cocycle `f` of
degree `n + 1`, a metrized line: the functions of the choices that are invariant under all
transition factors, and the form `⟪s, s'⟫ = conj (s t) * s' t` whose restriction to them is
their inner product.


-/
def transgressionLine [CompactSpace Y] [BoundarylessManifold I Y] (o : ManifoldOrientation I Y)
    (f : CircleCochain G (n + 1)) :
    Submodule ℂ (P.LineChoice n o → ℂ) ×
      ((P.LineChoice n o → ℂ) →ₗ⋆[ℂ] (P.LineChoice n o → ℂ) →ₗ[ℂ] ℂ) :=
  (P.lineSections o f, if h : Nonempty (P.LineChoice n o) then P.choiceForm h.some else 0)

variable {P} {Q : PrincipalBundle G Y} [CompactSpace Y] [BoundarylessManifold I Y]

/-- A choice for the target of an isomorphism pulled back to its source. -/
def LineChoice.comap (φ : P.Iso Q) (t : Q.LineChoice n o) : P.LineChoice n o where
  label := t.label ∘ φ
  isLabelling := (P.pullbackEval_iso φ (fun _ : Fin 0 → G ↦ 0) t.isLabelling).1
  cycle := t.cycle
  isFundamentalCycle := t.isFundamentalCycle

omit [CompactSpace Y] [BoundarylessManifold I Y] in
theorem labellingPrism_iso (φ : P.Iso Q) (f : CircleCochain G (n + 1)) {ψ ψ' : Q.TotalSpace → G}
    (hψ : Q.IsLabelling ψ) (hψ' : Q.IsLabelling ψ') :
    P.labellingPrism (n := n) f (ψ ∘ φ) (ψ' ∘ φ) = Q.labellingPrism f ψ ψ' := by
  funext σ
  obtain ⟨g, hg⟩ := Q.exists_smul_lift (σ := σ)
    (τ := ⟨φ ∘ P.lift σ, φ.toHomeomorph.continuous.comp (P.lift σ).continuous⟩)
    fun t ↦ (φ.proj_apply _).trans (P.proj_lift σ t)
  have key : ∀ θ, Q.IsLabelling θ →
      P.vertexLabels (θ ∘ φ) σ = fun i ↦ Q.vertexLabels θ σ i * g.unop := by
    intro θ hθ
    funext i
    have := hg (simplexVertex i)
    simp only [ContinuousMap.coe_mk, Function.comp_apply] at this
    simp only [vertexLabels, Function.comp_apply]
    rw [this, ← MulOpposite.op_unop g]
    exact hθ _ _
  rw [labellingPrism, labellingPrism, key ψ hψ, key ψ' hψ', prismSum_edgeLabels_mul_right]

/-- The lift of the morphisms of the groupoid of bundles over a fixed manifold to the line bundle
on it: the map of transgression lines induced by an isomorphism, which in the trivialisations by a
choice and its pullback is the identity.


-/
def Iso.lineMap (φ : P.Iso Q) (o : ManifoldOrientation I Y) (f : CircleCochain G (n + 1)) :
    (P.transgressionLine o f).1 →ₗ[ℂ] (Q.transgressionLine o f).1 where
  toFun s := ⟨fun t ↦ s.1 (t.comap φ), fun t t' a e ↦ by
    have h := s.2 (t.comap φ) (t'.comap φ) a e
    refine h.trans ?_
    simp only [transitionFactor, LineChoice.comap,
      (P.pullbackEval_iso φ f t.isLabelling).2,
      labellingPrism_iso φ f t.isLabelling t'.isLabelling]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end PrincipalBundle

variable [CompactSpace Y] [BoundarylessManifold I Y]

/-- The families of elements of the lines of the bundles in a class that are invariant under all
isomorphisms. -/
def IsoClasses.classSections (q : IsoClasses G Y) (o : ManifoldOrientation I Y)
    (f : CircleCochain G (n + 1)) :
    Submodule ℂ (∀ P : {P : PrincipalBundle G Y // P.isoClass = q}, P.1.LineChoice n o → ℂ) where
  carrier := {s | ∃ h : ∀ P : {P : PrincipalBundle G Y // P.isoClass = q},
      s P ∈ (P.1.transgressionLine o f).1,
    ∀ (P Q : {P : PrincipalBundle G Y // P.isoClass = q}) (φ : P.1.Iso Q.1),
      φ.lineMap o f ⟨s P, h P⟩ = ⟨s Q, h Q⟩}
  add_mem' := fun ⟨h, hs⟩ ⟨h', hs'⟩ ↦ ⟨fun P ↦ add_mem (h P) (h' P), fun P Q φ ↦
    (map_add (φ.lineMap o f) ⟨_, h P⟩ ⟨_, h' P⟩).trans (congrArg₂ (· + ·) (hs P Q φ) (hs' P Q φ))⟩
  zero_mem' := ⟨fun _ ↦ zero_mem _, fun _ _ φ ↦ map_zero (φ.lineMap o f)⟩
  smul_mem' r _ := fun ⟨h, hs⟩ ↦ ⟨fun P ↦ Submodule.smul_mem _ r (h P), fun P Q φ ↦
    (map_smul (φ.lineMap o f) r ⟨_, h P⟩).trans (congrArg (r • ·) (hs P Q φ))⟩

/-- The fibre over an isomorphism class of the degenerate metrized line bundle on classes: the
families of elements of the lines of the bundles in the class that are invariant under all
isomorphisms, with the inner product of the values at a bundle of the class.


-/
def IsoClasses.line (q : IsoClasses G Y) (o : ManifoldOrientation I Y)
    (f : CircleCochain G (n + 1)) :
    Submodule ℂ (∀ P : {P : PrincipalBundle G Y // P.isoClass = q}, P.1.LineChoice n o → ℂ) ×
      ((∀ P : {P : PrincipalBundle G Y // P.isoClass = q}, P.1.LineChoice n o → ℂ) →ₗ⋆[ℂ]
        (∀ P : {P : PrincipalBundle G Y // P.isoClass = q}, P.1.LineChoice n o → ℂ) →ₗ[ℂ] ℂ) :=
  let P : {P : PrincipalBundle G Y // P.isoClass = q} := ⟨Quot.out q, Quot.out_eq q⟩
  (q.classSections o f,
    ((P.1.transgressionLine o f).2.comp (LinearMap.proj P)).compl₂ (LinearMap.proj P))

/-- The state space of Dijkgraaf–Witten theory on a closed oriented manifold, `L²` of the set of
classes of bundles with values in the degenerate metrized line bundle on that set: all sections,
with the inner product `⟪s, s'⟫ = ∑ mass q * ⟪s q, s' q⟫`.


-/
def twistedStateSpace [Finite G] (o : ManifoldOrientation I Y) (f : CircleCochain G (n + 1)) :
    Submodule ℂ (∀ (q : IsoClasses G Y) (P : {P : PrincipalBundle G Y // P.isoClass = q}),
        P.1.LineChoice n o → ℂ) ×
      ((∀ (q : IsoClasses G Y) (P : {P : PrincipalBundle G Y // P.isoClass = q}),
          P.1.LineChoice n o → ℂ) →ₗ⋆[ℂ]
        (∀ (q : IsoClasses G Y) (P : {P : PrincipalBundle G Y // P.isoClass = q}),
          P.1.LineChoice n o → ℂ) →ₗ[ℂ] ℂ) :=
  (Submodule.pi Set.univ fun q ↦ (q.line o f).1, ∑ᶠ q : IsoClasses G Y,
    (q.mass : ℂ) • ((q.line o f).2.comp (LinearMap.proj q)).compl₂ (LinearMap.proj q))

/-- The families of elements of the lines of all bundles that are invariant under all
isomorphisms. -/
def sectionsSubmodule (o : ManifoldOrientation I Y) (f : CircleCochain G (n + 1)) :
    Submodule ℂ (∀ P : PrincipalBundle G Y, P.LineChoice n o → ℂ) where
  carrier := {s | ∃ h : ∀ P, s P ∈ (PrincipalBundle.transgressionLine P o f).1,
    ∀ (P Q : PrincipalBundle G Y) (φ : P.Iso Q), φ.lineMap o f ⟨s P, h P⟩ = ⟨s Q, h Q⟩}
  add_mem' := fun ⟨h, hs⟩ ⟨h', hs'⟩ ↦ ⟨fun P ↦ add_mem (h P) (h' P), fun P Q φ ↦
    (map_add (φ.lineMap o f) ⟨_, h P⟩ ⟨_, h' P⟩).trans (congrArg₂ (· + ·) (hs P Q φ) (hs' P Q φ))⟩
  zero_mem' := ⟨fun _ ↦ zero_mem _, fun _ _ φ ↦ map_zero (φ.lineMap o f)⟩
  smul_mem' r _ := fun ⟨h, hs⟩ ↦ ⟨fun P ↦ Submodule.smul_mem _ r (h P), fun P Q φ ↦
    (map_smul (φ.lineMap o f) r ⟨_, h P⟩).trans (congrArg (r • ·) (hs P Q φ))⟩

/-- The inner product space of invariant sections of the transgression lines over the groupoid of
all bundles, with `⟪v, v'⟫ = ∑ mass [P] * ⟪v P, v' P⟫` over the classes.


-/
def invariantSections [Finite G] (o : ManifoldOrientation I Y) (f : CircleCochain G (n + 1)) :
    Submodule ℂ (∀ P : PrincipalBundle G Y, P.LineChoice n o → ℂ) ×
      ((∀ P : PrincipalBundle G Y, P.LineChoice n o → ℂ) →ₗ⋆[ℂ]
        (∀ P : PrincipalBundle G Y, P.LineChoice n o → ℂ) →ₗ[ℂ] ℂ) :=
  (sectionsSubmodule o f, ∑ᶠ q : IsoClasses G Y,
    let P : PrincipalBundle G Y := Quot.out q
    (q.mass : ℂ) •
      ((P.transgressionLine o f).2.comp (LinearMap.proj P)).compl₂ (LinearMap.proj P))

end Canon.FiniteGauge

end

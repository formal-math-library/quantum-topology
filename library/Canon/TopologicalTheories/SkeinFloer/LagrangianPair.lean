/-
The perverse sheaf of a pair of complex Lagrangians with spin structures.
-/
import Canon.TopologicalTheories.SkeinFloer.VanishingCycles
import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The perverse sheaf of an intersection of complex Lagrangians

Bussi attaches to two complex Lagrangians with spin structures a perverse sheaf on their
intersection, glued from the twisted sheaves of vanishing cycles of the local charts in which the
second Lagrangian is the graph of a differential over the first.  Here the charts come in
holomorphic families, and a complex of sheaves is this perverse sheaf when it is identified with
the twisted vanishing cycles of every family, naturally in restriction and change of parameters.

## Main definitions

* `FarTopology.SkeinFloer.PairData`: the pair inside a normed space.
* `FarTopology.SkeinFloer.ChartFamily`: holomorphic families of charts.
* `FarTopology.SkeinFloer.IsPerverseSheafOfPair`: the gluing property.
-/

open CategoryTheory Limits TopologicalSpace Topology Filter Set

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `χ` parametrises the set `S` near `x`: it is holomorphic and immersive at the origin, takes it
to `x`, and carries neighbourhoods of the origin into `S` and onto neighbourhoods of `x` in `S`. -/
def IsParametrisation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Set V) (x : V)
    (χ : E → V) : Prop :=
  AnalyticAt ℂ χ 0 ∧ χ 0 = x ∧ Function.Injective (fderiv ℂ χ 0) ∧ (∀ᶠ z in 𝓝 0, χ z ∈ S) ∧
    𝓝[S] x ≤ map χ (𝓝 0)

/-- The coefficient of a pulled back two-form on two constant vectors. -/
def pullbackCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω : V → LinearMap.BilinForm ℂ V) (χ : E → V) (u v : E) (z : E) : ℂ :=
  ω (χ z) (fderiv ℂ χ z u) (fderiv ℂ χ z v)

/-- Near `x` the set `M` is a complex manifold of dimension `2 * n` on which `ω` is a holomorphic
two-form, closed and non-degenerate at `x`. -/
def IsSymplecticAt (n : ℕ) (M : Set V) (ω : V → LinearMap.BilinForm ℂ V) (x : V) : Prop :=
  ∃ χ : (Fin n → ℂ) × (Fin n → ℂ) → V, IsParametrisation M x χ ∧
    (∀ u v, AnalyticAt ℂ (pullbackCoeff ω χ u v) 0) ∧
    (∀ u v w, fderiv ℂ (pullbackCoeff ω χ v w) 0 u + fderiv ℂ (pullbackCoeff ω χ w u) 0 v +
      fderiv ℂ (pullbackCoeff ω χ u v) 0 w = 0) ∧
    ∀ u, (∀ v, pullbackCoeff ω χ u v 0 = 0) → u = 0

/-- Near `x` the set `L` is a complex manifold of dimension `n` on whose tangent space at `x` the
two-form `ω` vanishes and the form `η` of degree `n` does not. -/
def IsLagrangianAt (n : ℕ) (L : Set V) (ω : V → LinearMap.BilinForm ℂ V)
    (η : V → V [⋀^Fin n]→ₗ[ℂ] ℂ) (x : V) : Prop :=
  ∃ σ : (Fin n → ℂ) → V, IsParametrisation L x σ ∧ (∀ u v, pullbackCoeff ω σ u v 0 = 0) ∧
    η x (fun j => fderiv ℂ σ 0 (Pi.single j 1)) ≠ 0

/-- A pair of complex Lagrangians with spin structures in a complex symplectic manifold inside a
complex normed space: the manifold with its holomorphic closed non-degenerate two-form, two
complex Lagrangian submanifolds and on each a continuous volume form, whose square roots are the
spin structure.

See more: abouzaid-manolescu-sheaf-theoretic-model p.25
See more: abouzaid-manolescu-sheaf-theoretic-model p.21
Convention: the manifold is a subset of a normed space with holomorphic immersive parametrisations; forms matter on tangent vectors only; a spin structure is the square roots of a nowhere zero continuous volume form: canonical bundles are trivial, as for the framed Lagrangians `SL₂(ℂ)ᵍ`. -/
structure PairData (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  /-- The common degree of the two fields of top forms. -/
  halfDim : ℕ
  /-- The ambient subset. -/
  ambient : Set V
  /-- The first subset. -/
  fst : Set V
  /-- The second subset. -/
  snd : Set V
  /-- The first subset lies in the ambient one. -/
  fst_subset : fst ⊆ ambient
  /-- The second subset lies in the ambient one. -/
  snd_subset : snd ⊆ ambient
  /-- The two-form. -/
  form : V → LinearMap.BilinForm ℂ V
  /-- The two-form is alternating. -/
  form_isAlt : ∀ x, (form x).IsAlt
  /-- The field of forms on the first subset. -/
  fstVolume : V → V [⋀^Fin halfDim]→ₗ[ℂ] ℂ
  /-- The field of forms on the second subset. -/
  sndVolume : V → V [⋀^Fin halfDim]→ₗ[ℂ] ℂ
  /-- The forms on the first subset are continuous along it. -/
  fstVolume_continuousOn :
    ContinuousOn (fun p : V × (Fin halfDim → V) => fstVolume p.1 p.2) (fst ×ˢ Set.univ)
  /-- The forms on the second subset are continuous along it. -/
  sndVolume_continuousOn :
    ContinuousOn (fun p : V × (Fin halfDim → V) => sndVolume p.1 p.2) (snd ×ˢ Set.univ)
  /-- The ambient subset is a complex symplectic manifold. -/
  isSymplecticAt : ∀ x ∈ ambient, IsSymplecticAt halfDim ambient form x
  /-- The first subset is a complex Lagrangian, with a volume form. -/
  fst_isLagrangianAt : ∀ x ∈ fst, IsLagrangianAt halfDim fst form fstVolume x
  /-- The second subset is a complex Lagrangian, with a volume form. -/
  snd_isLagrangianAt : ∀ x ∈ snd, IsLagrangianAt halfDim snd form sndVolume x

/-- The intersection of the two subsets, as a space. -/
abbrev PairData.intersection (L : PairData V) : TopCat.{0} :=
  TopCat.of ↥(L.fst ∩ L.snd)

/-- The standard complex vector space of dimension `n`. -/
abbrev Coord (n : ℕ) : Type := Fin n → ℂ

variable {d n : ℕ}

/-- The differential of a function of parameters and coordinates in the coordinate directions. -/
def coordGradient (f : Coord d × Coord n → ℂ) (z : Coord d × Coord n) : Coord n :=
  fun j => fderiv ℂ f z (0, Pi.single j 1)

/-- The pairs of a parameter and coordinates which lie, with zero momentum, in a domain. -/
def zeroSection (T : Set (Coord d × Coord n × Coord n)) : Set (Coord d × Coord n) :=
  {z | (z.1, z.2, 0) ∈ T}

/-- The factor by which the projection of the graph of `df` to the zero section changes the
volume forms of the two Lagrangians, in the coordinates `κ`: the value of the first form on the
coordinate vectors of the zero section over that of the second on those of the graph. -/
def projectionRatio (L : PairData V) (κ : Coord d × Coord L.halfDim × Coord L.halfDim → V)
    (f : Coord d × Coord L.halfDim → ℂ) (z : Coord d × Coord L.halfDim) : ℂ :=
  L.fstVolume (κ (z.1, z.2, 0)) (fun j => fderiv ℂ κ (z.1, z.2, 0) (0, Pi.single j 1, 0)) /
    L.sndVolume (κ (z.1, z.2, coordGradient f z)) (fun j =>
      fderiv ℂ κ (z.1, z.2, coordGradient f z)
        (0, Pi.single j 1, fderiv ℂ (coordGradient f) z (0, Pi.single j 1)))

/-- A holomorphic family of `L₀`-charts with coordinates on the first Lagrangian.  For each
parameter `t` in an open subset of `ℂᵈ` the map `(q, p) ↦ map (t, q, p)` carries an open subset of
`T*ℂⁿ` isomorphically onto an open subset of the symplectic manifold, the form `∑ dpᵢ ∧ dqᵢ` to
its form, the zero section onto the first Lagrangian and the graph of `d_q gen` onto the second.
A family with `d = 0` is one chart.

See more: abouzaid-manolescu-sheaf-theoretic-model p.26
Convention: charts have coordinates on the first Lagrangian, come in holomorphic families and lie in a normed space; `T*U` is an open neighbourhood of the zero section containing the graph; the form is `dp ∧ dq`; `f` is normalised to vanish on the critical set; the ratio of the volume forms has no zero. -/
structure ChartFamily (L : PairData V) where
  /-- The number of parameters. -/
  paramDim : ℕ
  /-- The domain in parameters, coordinates and momenta. -/
  domain : Set (Coord paramDim × Coord L.halfDim × Coord L.halfDim)
  /-- The charts, inverted. -/
  map : Coord paramDim × Coord L.halfDim × Coord L.halfDim → V
  /-- The generating functions. -/
  gen : Coord paramDim × Coord L.halfDim → ℂ
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The charts are holomorphic. -/
  analyticOn_map : AnalyticOnNhd ℂ map domain
  /-- The generating functions are holomorphic. -/
  analyticOn_gen : AnalyticOnNhd ℂ gen (zeroSection domain)
  /-- The domain contains the graph of the differential. -/
  graph_mem : ∀ z ∈ zeroSection domain, (z.1, z.2, coordGradient gen z) ∈ domain
  /-- The charts land in the symplectic manifold. -/
  mem_ambient : ∀ x ∈ domain, map x ∈ L.ambient
  /-- Each chart is injective. -/
  injective : ∀ t a b, (t, a) ∈ domain → (t, b) ∈ domain → map (t, a) = map (t, b) → a = b
  /-- Each chart has open image in the manifold. -/
  isOpen_image : ∀ t, ∃ O : Set V, IsOpen O ∧
    O ∩ L.ambient = (fun a => map (t, a)) '' {a | (t, a) ∈ domain}
  /-- Each chart is symplectic. -/
  form_eq : ∀ x ∈ domain, ∀ a b : Coord L.halfDim × Coord L.halfDim,
    L.form (map x) (fderiv ℂ map x (0, a)) (fderiv ℂ map x (0, b)) =
      ∑ i, (a.2 i * b.1 i - b.2 i * a.1 i)
  /-- The first Lagrangian is the zero section. -/
  mem_fst_iff : ∀ t q p, (t, q, p) ∈ domain → (map (t, q, p) ∈ L.fst ↔ p = 0)
  /-- The second Lagrangian is the graph of the differential. -/
  mem_snd_iff : ∀ t q p, (t, q, p) ∈ domain →
    (map (t, q, p) ∈ L.snd ↔ (t, q) ∈ zeroSection domain ∧ p = coordGradient gen (t, q))
  /-- The generating functions vanish on their critical sets. -/
  gen_eq_zero : ∀ z ∈ zeroSection domain, coordGradient gen z = 0 → gen z = 0
  /-- The ratio of the volume forms has no zero. -/
  ratio_ne_zero : ∀ z ∈ zeroSection domain, projectionRatio L map gen z ≠ 0

namespace ChartFamily

variable {L : PairData V} (c : ChartFamily L)

/-- The base of a family: parameters and coordinates. -/
abbrev base : TopCat.{0} := TopCat.of ↥(zeroSection c.domain)

/-- The critical set of a family in its base. -/
abbrev crit : TopCat.{0} :=
  TopCat.of {z : ↥(zeroSection c.domain) // coordGradient c.gen z.1 = 0}

/-- The inclusion of the critical set in the base. -/
def critIncl : c.crit ⟶ c.base :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- A critical point is carried to a point of both Lagrangians. -/
theorem map_mem_inter (z : c.crit) :
    c.map (z.1.1.1, z.1.1.2, 0) ∈ L.fst ∩ L.snd :=
  ⟨(c.mem_fst_iff _ _ _ z.1.2).2 rfl, (c.mem_snd_iff _ _ _ z.1.2).2 ⟨z.1.2, z.2.symm⟩⟩

/-- The point of the intersection under a critical point. -/
def toIntersection : c.crit ⟶ L.intersection :=
  TopCat.ofHom ⟨fun z => ⟨c.map (z.1.1.1, z.1.1.2, 0), c.map_mem_inter z⟩,
    (c.analyticOn_map.continuousOn.comp_continuous (by fun_prop) fun z => z.1.2).subtype_mk _⟩

/-- The twisted vanishing cycles of a family, on its critical set. -/
def vanishingCycles (k : Type) [Field k] : CochainComplex (c.crit.Sheaf (ModuleCat.{0} k)) ℤ :=
  twistedVanishingCycles k (fun z : c.base => c.gen z.1)
    (fun z : c.base => projectionRatio L c.map c.gen z.1) c.critIncl L.halfDim

/-- The base of a family is open. -/
theorem isOpen_zeroSection : IsOpen (zeroSection c.domain) :=
  c.isOpen_domain.preimage (by fun_prop)

/-- A map of families: a holomorphic change of parameters under which the charts and generating
functions of the source are restrictions of those of the target.

See more: abouzaid-manolescu-sheaf-theoretic-model p.26
Convention: restriction to smaller charts and specialisation of parameters are both such maps; coordinates are not changed. -/
structure Hom (c' c : ChartFamily L) where
  /-- The change of parameters. -/
  param : Coord c'.paramDim → Coord c.paramDim
  /-- The change of parameters is holomorphic. -/
  analyticOn_param : AnalyticOnNhd ℂ (fun x => param x.1) c'.domain
  /-- The domain goes into the domain. -/
  mem_domain : ∀ x ∈ c'.domain, (param x.1, x.2) ∈ c.domain
  /-- The charts agree. -/
  map_eq : ∀ x ∈ c'.domain, c'.map x = c.map (param x.1, x.2)
  /-- The generating functions agree. -/
  gen_eq : ∀ z ∈ zeroSection c'.domain, c'.gen z = c.gen (param z.1, z.2)

namespace Hom

variable {c} {c' : ChartFamily L} (g : Hom c' c)

/-- The change of parameters is differentiable at the parameters of the source. -/
theorem differentiableAt_param {x : Coord c'.paramDim × Coord L.halfDim × Coord L.halfDim}
    (hx : x ∈ c'.domain) : DifferentiableAt ℂ g.param x.1 := by
  have h := (g.analyticOn_param x hx).differentiableAt
  exact h.comp x.1 (f := fun t => (t, x.2)) (by fun_prop)

/-- The base goes into the base. -/
theorem mem_zeroSection {z : Coord c'.paramDim × Coord L.halfDim}
    (hz : z ∈ zeroSection c'.domain) : (g.param z.1, z.2) ∈ zeroSection c.domain :=
  g.mem_domain _ hz

/-- The differentials in the coordinate directions agree. -/
theorem coordGradient_eq {z : Coord c'.paramDim × Coord L.halfDim}
    (hz : z ∈ zeroSection c'.domain) :
    coordGradient c'.gen z = coordGradient c.gen (g.param z.1, z.2) := by
  have hp : HasFDerivAt (fun w : Coord c'.paramDim × Coord L.halfDim => (g.param w.1, w.2))
      (((fderiv ℂ g.param z.1).comp (ContinuousLinearMap.fst ℂ _ _)).prod
        (ContinuousLinearMap.snd ℂ _ _)) z :=
    ((g.differentiableAt_param hz).hasFDerivAt.comp z hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have he : c'.gen =ᶠ[𝓝 z] fun w => c.gen (g.param w.1, w.2) :=
    eventually_of_mem (c'.isOpen_zeroSection.mem_nhds hz) g.gen_eq
  have h : HasFDerivAt c'.gen _ z :=
    (((c.analyticOn_gen _ (g.mem_zeroSection hz)).differentiableAt.hasFDerivAt.comp z hp)
      ).congr_of_eventuallyEq he
  funext j
  rw [coordGradient, coordGradient, h.fderiv]
  simp

/-- The ratios of the volume forms agree. -/
theorem projectionRatio_eq {z : Coord c'.paramDim × Coord L.halfDim}
    (hz : z ∈ zeroSection c'.domain) :
    projectionRatio L c'.map c'.gen z = projectionRatio L c.map c.gen (g.param z.1, z.2) := by
  have hm : ∀ x ∈ c'.domain, ∀ a : Coord L.halfDim × Coord L.halfDim,
      fderiv ℂ c'.map x (0, a) = fderiv ℂ c.map (g.param x.1, x.2) (0, a) := by
    intro x hx a
    have hp : HasFDerivAt
        (fun w : Coord c'.paramDim × Coord L.halfDim × Coord L.halfDim => (g.param w.1, w.2))
        (((fderiv ℂ g.param x.1).comp (ContinuousLinearMap.fst ℂ _ _)).prod
          (ContinuousLinearMap.snd ℂ _ _)) x :=
      ((g.differentiableAt_param hx).hasFDerivAt.comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have he : c'.map =ᶠ[𝓝 x] fun w => c.map (g.param w.1, w.2) :=
      eventually_of_mem (c'.isOpen_domain.mem_nhds hx) g.map_eq
    have h : HasFDerivAt c'.map _ x :=
      ((c.analyticOn_map _ (g.mem_domain x hx)).differentiableAt.hasFDerivAt.comp x hp
        ).congr_of_eventuallyEq he
    rw [h.fderiv]
    simp
  have hg : ∀ v, fderiv ℂ (coordGradient c'.gen) z (0, v) =
      fderiv ℂ (coordGradient c.gen) (g.param z.1, z.2) (0, v) := by
    intro v
    have hp : HasFDerivAt (fun w : Coord c'.paramDim × Coord L.halfDim => (g.param w.1, w.2))
        (((fderiv ℂ g.param z.1).comp (ContinuousLinearMap.fst ℂ _ _)).prod
          (ContinuousLinearMap.snd ℂ _ _)) z :=
      ((g.differentiableAt_param hz).hasFDerivAt.comp z hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have he : coordGradient c'.gen =ᶠ[𝓝 z] fun w => coordGradient c.gen (g.param w.1, w.2) :=
      eventually_of_mem (c'.isOpen_zeroSection.mem_nhds hz) fun w hw => g.coordGradient_eq hw
    have hd : DifferentiableAt ℂ (coordGradient c.gen) (g.param z.1, z.2) :=
      differentiableAt_pi.2 fun j =>
        ((ContinuousLinearMap.apply ℂ ℂ (0, Pi.single j 1)).differentiableAt.comp _
          (c.analyticOn_gen _ (g.mem_zeroSection hz)).fderiv.differentiableAt :)
    have h : HasFDerivAt (coordGradient c'.gen) _ z :=
      (hd.hasFDerivAt.comp (g := coordGradient c.gen) z hp).congr_of_eventuallyEq he
    rw [h.fderiv]
    simp
  simp only [projectionRatio, hm _ hz, hm _ (c'.graph_mem z hz), hg]
  rw [g.map_eq _ hz, g.map_eq _ (c'.graph_mem z hz), g.coordGradient_eq hz]

/-- The map of bases. -/
def baseMap : c'.base ⟶ c.base :=
  TopCat.ofHom ⟨fun z => ⟨(g.param z.1.1, z.1.2), g.mem_zeroSection z.2⟩,
    ((g.analyticOn_param.continuousOn.comp_continuous
      (f := fun z : c'.base => ((z.1.1, z.1.2, 0) :
        Coord c'.paramDim × Coord L.halfDim × Coord L.halfDim)) (by fun_prop) fun z => z.2).prodMk
      (by fun_prop)).subtype_mk _⟩

/-- The map of critical sets. -/
def critMap : c'.crit ⟶ c.crit :=
  TopCat.ofHom ⟨fun z => ⟨g.baseMap z.1,
      show coordGradient c.gen (g.param z.1.1.1, z.1.1.2) = 0 by
        rw [← g.coordGradient_eq z.1.2]; exact z.2⟩,
    (g.baseMap.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The map of critical sets lies over the intersection. -/
theorem critMap_toIntersection : g.critMap ≫ c.toIntersection = c'.toIntersection := by
  ext z : 1
  exact Subtype.ext (g.map_eq _ z.1.2).symm

/-- Pullback of the twisted vanishing cycles along a map of families. -/
def vanishingCyclesPullback (k : Type) [Field k] :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) g.critMap).mapHomologicalComplex _).obj
        (c.vanishingCycles k) ⟶ c'.vanishingCycles k :=
  twistedVanishingCyclesPullback k (i := c.critIncl) (i' := c'.critIncl) (j := g.critMap)
    (G := g.baseMap) rfl (fun z => g.gen_eq z.1 z.2) (fun z => g.projectionRatio_eq z.2) _

/-- The canonical isomorphism between inverse images from the intersection. -/
def intersectionPullbackIso (k : Type) [Field k] :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) c.toIntersection).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) g.critMap).mapHomologicalComplex _ ≅
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) c'.toIntersection).mapHomologicalComplex _ :=
  NatIso.mapHomologicalComplex
    (sheafPullbackComp k g.critMap c.toIntersection ≪≫
      eqToIso (by rw [g.critMap_toIntersection])) _

end Hom

end ChartFamily

variable (L : PairData V) (k : Type) [Field k]

/-- A bounded below complex of sheaves `K` on the intersection is Bussi's perverse sheaf of the
pair: charts cover the intersection, and `K` has, over the critical set of every family of
charts, an isomorphism in the derived category with the twisted vanishing cycles of the family,
these isomorphisms commuting with the pullbacks along all maps of families.  In particular `K` is,
near each point, isomorphic to twisted vanishing cycles.

See more: abouzaid-manolescu-sheaf-theoretic-model p.26
See more: abouzaid-manolescu-sheaf-theoretic-model p.25
Convention: naturality in the chart is compatibility with restriction and holomorphic change of parameters in families of charts, with which uniqueness is proved for clean examples only; covering by charts, true for complex Lagrangians, is part of the predicate; coefficients are a field. -/
def IsPerverseSheafOfPair (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))) :
    Prop :=
  (∀ x : L.intersection, ∃ c : ChartFamily L, c.paramDim = 0 ∧ x ∈ range c.toIntersection) ∧
    ∃ θ : ∀ c : ChartFamily L,
        DerivedCategory.Q.obj (((TopCat.Sheaf.pullback (ModuleCat.{0} k)
          c.toIntersection).mapHomologicalComplex _).obj K.obj) ≅
          DerivedCategory.Q.obj (c.vanishingCycles k),
      ∀ (c' c : ChartFamily L) (g : ChartFamily.Hom c' c),
        DerivedCategory.Q.map ((g.intersectionPullbackIso k).hom.app K.obj) ≫ (θ c').hom =
          (TopCat.Sheaf.pullback (ModuleCat.{0} k) g.critMap).mapDerivedCategoryFactors.inv.app
              _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{0} k) g.critMap).mapDerivedCategory.map
              (θ c).hom ≫
            (TopCat.Sheaf.pullback (ModuleCat.{0} k) g.critMap).mapDerivedCategoryFactors.hom.app
              _ ≫
            DerivedCategory.Q.map (g.vanishingCyclesPullback k)

end FarTopology.SkeinFloer

end

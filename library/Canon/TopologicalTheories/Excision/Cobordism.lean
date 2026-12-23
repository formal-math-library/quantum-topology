/-
Maps of twisted singular instanton homology induced by cobordisms with almost complex structures.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The map of a cobordism with an almost complex structure

A bifold cobordism `(W, S)` with two cylindrical ends, a surface `ω` dual to `w₂`, a group `φ` of
mod 2 classes and an almost complex structure `J` that restricts to the fields of the two ends
gives a homomorphism of the twisted instanton complexes of its ends.  It counts the instantons of
index zero up to the isomorphisms whose obstruction to determinant one lies in `φ`, and `J` gives
their signs: the homotopy from the linearised operator to its complex linear part carries the
orientation of the start to that of the finish.

The operators act from the weighted Sobolev space `exp (-ε t) L²₅` of 1-forms to the space
`exp (-ε t) L²₄` of pairs of a section and a self-dual 2-form, for small `ε > 0`.  In dimension
four the elements of these spaces are functions of class `C²` and of class `C¹`.

## Main definitions

* `FarTopology.Excision.CobordismData`: the auxiliary data of a cobordism.
* `FarTopology.Excision.weightedForms`, `weightedValues`: the spaces `exp (-ε t) L²_k`.
* `FarTopology.Excision.CobordismData.variations`, `values`: those of a cobordism.
* `FarTopology.Excision.CobordismData.IsInstanton`, `HasIndex`, `IsGood`: moduli spaces.
* `FarTopology.Excision.CobordismData.chainMap`, `inducedMap`: the map `I(W, S)^φ`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open SingularInstanton (Border TransportSign IsLinearOn)

noncomputable section

namespace FarTopology.Excision

/-- A border carried along a map `e` of the right-hand sides and a map `e'` of the unknowns. -/
def carryBorder {U T U' T' : Type*} (e : T → T') (e' : U' → U) :
    Border U T → Border U' T'
  | ⟨m, n, ψ, Q, M⟩ => ⟨m, n, fun j => e (ψ j), fun u => Q (e' u), M⟩

open Classical in
/-- The time of a point of an end: `t` for `|t| ≥ 2`, tapered to `0` at distance `1`, and `0` off
the end. -/
def endTime {M W : Type*} (collar : ℝ × M → W) (T : Set ℝ) (m : W) : ℝ :=
  if h : m ∈ collar '' (T ×ˢ univ) then h.choose.1 * Real.smoothTransition (|h.choose.1| - 1)
  else 0

/-- The class `s₀` is the restriction of the class `s` along the map `f`. -/
def CobordismData.IsRestriction {M W : Type} [TopologicalSpace M] [TopologicalSpace W] (f : M → W)
    (s : signClasses W) (s₀ : signClasses M) : Prop :=
  ∀ (x : M) (γ : Path x x) (δ : Path (f x) (f x)), (∀ u, δ u = f (γ u)) → s.1 (f x) δ = s₀.1 x γ

/-- The half cylinders `left` at the times before `-1` and `right` at the times after `1` are ends
of `W`: they are disjoint, their far parts are closed and what lies between these is compact. -/
def CobordismData.IsEndPair {M M' W : Type} [TopologicalSpace W] (left : ℝ × M → W)
    (right : ℝ × M' → W) : Prop :=
  Disjoint (left '' (Iio (-1) ×ˢ univ)) (right '' (Ioi 1 ×ˢ univ)) ∧
    IsCompact (left '' (Iio (-2) ×ˢ univ) ∪ right '' (Ioi 2 ×ˢ univ))ᶜ ∧
    (∀ c < -1, IsClosed (left '' (Iic c ×ˢ univ))) ∧ ∀ c > 1, IsClosed (right '' (Ici c ×ˢ univ))

/-- The set `w₄` meets the half cylinders `left` and `right` in the curves `w` and `w'`. -/
def CobordismData.MeetsInCurves {Y Y' W : Type*} (left : ℝ × Y → W) (right : ℝ × Y' → W)
    (w₄ : Set W) (w : Set Y) (w' : Set Y') : Prop :=
  (∀ t < (-1 : ℝ), ∀ y, left (t, y) ∈ w₄ ↔ y ∈ w) ∧
    ∀ t > (1 : ℝ), ∀ y, right (t, y) ∈ w₄ ↔ y ∈ w'

/-- The square of the norm of `exp (ε t) v` in `L²_k` over the part `C` of a chart in which the time
`t` is the first coordinate. -/
def normSq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) (k : ℕ)
    (C : Set (Coord 4)) (v : Coord 4 → F) : ENNReal :=
  ∑ j ∈ Finset.range (k + 1),
    ∫⁻ z in C, ‖iteratedFDeriv ℝ j (fun y => Real.exp (ε * y 0) • v y) z‖ₑ ^ 2

section Ends

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {g : BifoldMetric A} {S : Set M} {S' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}
  (e : CylindricalEnd g g₃ collar (Iio (-1))) (e' : CylindricalEnd g g₃' collar' (Ioi 1))
  (P : BifoldBundle A)

/-- The sections `φ n` tend to `u` in `exp (-ε t) L²_k`: at every point, and as a Cauchy sequence
over the compact parts of the charts and, with the weight, over the half cylinders on the compact
parts of the charts of the two ends. -/
def TendsToIn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) (k : ℕ)
    (φ : ℕ → A.Index → Coord 4 → F) (u : A.Index → Coord 4 → F) : Prop :=
  (∀ i z, Tendsto (fun n => φ n i z) atTop (𝓝 (u i z))) ∧
    (∀ i, ∀ C ⊆ A.domain i, IsCompact C →
      Tendsto (fun n : ℕ × ℕ => normSq 0 k C (φ n.1 i - φ n.2 i)) atTop (𝓝 0)) ∧
    (∀ i, ∀ C ⊆ A₃.domain i, IsCompact C →
      Tendsto (fun n : ℕ × ℕ => normSq ε k {z | z 0 ≤ -2 ∧ spacePart z ∈ C}
        (φ n.1 (e.index i) - φ n.2 (e.index i))) atTop (𝓝 0)) ∧
    ∀ i, ∀ C ⊆ A₃'.domain i, IsCompact C →
      Tendsto (fun n : ℕ × ℕ => normSq ε k {z | 2 ≤ z 0 ∧ spacePart z ∈ C}
        (φ n.1 (e'.index i) - φ n.2 (e'.index i))) atTop (𝓝 0)

/-- The section `v` vanishes off a compact subset of the cobordism. -/
def IsCompactlySupported {F : Type*} [Zero F] (v : A.Index → Coord 4 → F) : Prop :=
  ∃ C : Set W, IsCompact C ∧ ∀ i, ∀ z ∈ A.domain i, A.chart i z ∉ C → v i z = 0

/-- The 1-forms in `exp (-ε t) L²₅`. -/
def weightedForms (ε : ℝ) : Set (FrameOneForm A) :=
  {u | ∃ φ : ℕ → FrameOneForm A,
    (∀ n, P.IsOneForm (φ n) ∧ IsCompactlySupported (φ n)) ∧ TendsToIn e e' ε 5 φ u}

/-- A pair of a section and a 2-form as one function on each chart. -/
def valueAt (v : FrameZeroForm A × FrameTwoForm A) (i : A.Index) (z : Coord 4) :
    End3 × (Fin 4 → Fin 4 → End3) :=
  (v.1 i z, v.2 i z)

/-- The pairs of a section and a self-dual 2-form in `exp (-ε t) L²₄`. -/
def weightedValues (ε : ℝ) : Set (FrameZeroForm A × FrameTwoForm A) :=
  {v | ∃ φ : ℕ → FrameZeroForm A × FrameTwoForm A,
    (∀ n, P.IsZeroForm (φ n).1 ∧ P.IsTwoForm (φ n).2 ∧
      (∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g (φ n).2 i z μ ν = (φ n).2 i z μ ν) ∧
      IsCompactlySupported (valueAt (φ n))) ∧
    TendsToIn e e' ε 4 (fun n => valueAt (φ n)) (valueAt v)}

/-- The pair `v` is the limit of the images under `D` of smooth 1-forms that tend to `u` with their
first derivatives, uniformly on the compact parts of the charts. -/
def IsLimitImage (D : FrameOneForm A → FrameZeroForm A × FrameTwoForm A) (u : FrameOneForm A)
    (v : FrameZeroForm A × FrameTwoForm A) : Prop :=
  ∃ φ : ℕ → FrameOneForm A, (∀ n, P.IsOneForm (φ n)) ∧
    (∀ i, ∀ C ⊆ A.domain i, IsCompact C → TendstoUniformlyOn (fun n => φ n i) (u i) atTop C ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (φ n i)) (fderiv ℝ (u i)) atTop C) ∧
    ∀ i z, Tendsto (fun n => valueAt (D (φ n)) i z) atTop (𝓝 (valueAt v i z))

open Classical in
/-- The extension by continuity of the operator `D` from the smooth 1-forms to the 1-forms of class
`C¹`. -/
def extendForms (D : FrameOneForm A → FrameZeroForm A × FrameTwoForm A) (u : FrameOneForm A) :
    FrameZeroForm A × FrameTwoForm A :=
  if P.IsOneForm u then D u else if h : ∃! v, IsLimitImage P D u v then h.choose else 0

/-- The self-dual 2-form of the terms `V` and `V'` of the flow equations on the slices of the two
ends: half of each, so that `F⁺ + V = 0` reads on the ends as the perturbed flow equation. -/
def CobordismData.endsPerturbation (V : ℝ → FrameOneForm A₃) (V' : ℝ → FrameOneForm A₃') :
    FrameTwoForm A :=
  (endsForm e e' P (fun t => (0, (2 : ℝ)⁻¹ • V t)) fun t => (0, (2 : ℝ)⁻¹ • V' t)).2

/-- The connection `c` tends to `α` at the first end and to `β` at the second and solves
`F⁺ + V = 0`. -/
def CobordismData.IsInstanton.Solves {w : Set M} {w' : Set M'} {w₄ : Set W}
    (α : MarkedConnection A₃ univ w) (β : MarkedConnection A₃' univ w')
    (c : MarkedConnection A univ w₄) (V : FrameTwoForm A) : Prop :=
  e.IsAsymptotic c α (Iic (-2)) ∧ e'.IsAsymptotic c β (Ici 2) ∧
    ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g (curvature c.form) i z μ ν + V i z μ ν = 0

open Classical in
/-- The gauge fixed linearisation `(-d*, d⁺ + DV)` at the form `B` of the equation `F⁺ + V = 0` for
a term `V` that depends on the form, on smooth 1-forms, cut down to the domains of the charts. -/
def CobordismData.linearised.operator (g : BifoldMetric A) (B : FrameOneForm A)
    (V : FrameOneForm A → FrameTwoForm A) (u : FrameOneForm A) :
    FrameZeroForm A × FrameTwoForm A :=
  (fun i z => if z ∈ A.domain i then -covAdjoint g B u i z else 0,
    fun i z μ ν => if z ∈ A.domain i then selfDual g (covCurl B u) i z μ ν +
      deriv (fun s : ℝ => V (B + s • u) i z μ ν) 0 else 0)

/-- A pair of a section and a self-dual 2-form with the 2-form doubled. -/
def CobordismData.deformed.doubled (v : FrameZeroForm A × FrameTwoForm A) :
    FrameZeroForm A × FrameTwoForm A :=
  (v.1, (2 : ℝ) • v.2)

/-- A path on the line moved to the time `-T` of the first end: at the time `t` it is `v (t + T)`,
cut off between the times `-3` and `-2`. -/
def CobordismData.placeEarly.moved (T : ℝ) (v : PairPaths A₃) : PairPaths A₃ :=
  fun t => Real.smoothTransition (-t - 2) • v (t + T)

/-- A path on the first end, cut off there likewise, read back about the time `-T`. -/
def CobordismData.placeEarly.back (T : ℝ) (u : PairPaths A₃) : PairPaths A₃ :=
  translate T fun t => Real.smoothTransition (-t - 2) • u t

/-- A path on the line moved to the time `T` of the second end: at the time `t` it is `v (t - T)`,
cut off between the times `2` and `3`. -/
def CobordismData.placeLate.moved (T : ℝ) (v : PairPaths A₃) : PairPaths A₃ :=
  fun t => Real.smoothTransition (t - 2) • v (t - T)

/-- A path on the second end, cut off there likewise, read back about the time `T`. -/
def CobordismData.placeLate.back (T : ℝ) (u : PairPaths A₃) : PairPaths A₃ :=
  translate (-T) fun t => Real.smoothTransition (t - 2) • u t

/-- The distance of the time `t` of the first end from the time `-2`, at which the half cylinder
with the perturbation begins. -/
def CobordismData.perturb.earlyDistance (t : ℝ) : ℝ := -t - 2

/-- The distance of the time `t` of the second end from the time `2`, at which the half cylinder
with the perturbation begins. -/
def CobordismData.perturb.lateDistance (t : ℝ) : ℝ := t - 2

/-- The operator `D` is linear and has a framing with `d` more equations than unknowns. -/
def CobordismData.HasIndex.Framed {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] (D : U → V) (U₀ : Set U) (V₀ : Set V) (Q₀ : Set (U → ℝ)) (d : ℤ) : Prop :=
  IsLinearOn D U₀ V₀ ∧
    ∃ f : Border U V, (f.n : ℤ) - f.m = d ∧ f.IsFraming D U₀ V₀ Q₀

end Ends

end FarTopology.Excision

namespace Supplements

open FarTopology.Excision

/-- The set `w₄` is a smooth surface, closed as a set, with boundary on `S₄`: near a point off `S₄`
it is a plane, and where it meets `S₄` it is a half plane that leaves `S₄` along its edge, or a
plane that crosses `S₄` transversely in that one point. -/
def IsSurfaceLocus {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    (S₄ w₄ : Set W) : Prop :=
  IsClosed w₄ ∧
    (∀ x ∈ w₄ \ S₄, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W, x ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ w₄ ↔ φ y 2 = 0 ∧ φ y 3 = 0) ∧
    ∀ x ∈ w₄ ∩ S₄, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W, x ∈ φ.source ∧
      (∀ y ∈ φ.source, y ∈ S₄ ↔ φ y 2 = 0 ∧ φ y 3 = 0) ∧
        ((∀ y ∈ φ.source, y ∈ w₄ ↔ φ y 1 = 0 ∧ φ y 3 = 0 ∧ φ y 2 ∈ Ici 0) ∨
          ∀ y ∈ φ.source, y ∈ w₄ ↔ φ y 0 = 0 ∧ φ y 1 = 0)

/-- The connection `c` lies in the configuration space of the connections from `α` to `β`: it tends
to `α` at the first end and to `β` at the second. -/
def IsBetween {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ w₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {g : BifoldMetric A} {K w : Set M} {K' w' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M K}
    {A₃' : BifoldAtlas 3 (𝓡 3) M' K'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
    {collar : ℝ × M → W} {collar' : ℝ × M' → W} (e : CylindricalEnd g g₃ collar (Iio (-1)))
    (e' : CylindricalEnd g g₃' collar' (Ioi 1)) (α : MarkedConnection A₃ univ w)
    (β : MarkedConnection A₃' univ w') (c : MarkedConnection A univ w₄) : Prop :=
  e.IsAsymptotic c α (Iic (-2)) ∧ e'.IsAsymptotic c β (Ici 2)

/-- The homomorphism `f` is a chain map of the complexes with the parts `C i` and `C' i` and the
differentials `d` and `d'`: it commutes with the differentials and keeps the degrees. -/
def IsGradedMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (C : ZMod 2 → AddSubgroup A)
    (C' : ZMod 2 → AddSubgroup B) (d : A →+ A) (d' : B →+ B) (f : A →+ B) : Prop :=
  f.comp d = d'.comp f ∧ ∀ i, ∀ x ∈ C i, f x ∈ C' i

/-- The chains of parity `i` in the canonical mod 2 grading: those on the critical points whose
operator has an index of this parity. -/
def parityPart {L : TwistedLink} {φ : AddSubgroup (signClasses L.Y)} (a : TwistedFloerData L φ)
    (i : ZMod 2) : AddSubgroup a.Chain :=
  AddSubgroup.closure (SignedQuotient.point _ ''
    {p : a.OrientedPoint | (p.framing.n : ZMod 2) - p.framing.m = i})

end Supplements

namespace FarTopology.Excision

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]

/-- The field `ξ` is `J(∂/∂t)` on the end. -/
def CylindricalEnd.HasField {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Set Y}
    {A₃ : BifoldAtlas 3 (𝓡 3) Y K} {g₃ : BifoldMetric A₃} {collar : ℝ × Y → W} {T : Set ℝ}
    (e : CylindricalEnd g g₃ collar T) (J : ComplexField g) (ξ : OrbifoldField g₃) : Prop :=
  ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i,
    J.toFun (e.index i) (timeCons t x) 0 0 = 0 ∧
      ∀ k : Fin 3, J.toFun (e.index i) (timeCons t x) k.succ 0 = ξ.toFun i x k

/-- Auxiliary data on the cobordism `(W, S₄)` with cylindrical ends `left` and `right`, with the
surface `w₄` and the group `φ₄` of classes, from the 3-dimensional data `a` to the data `b`: the
surface has its boundary on `S₄` and meets the ends in the curves of the two ends, and the group
restricts onto their groups; there are an oriented bifold structure, made by normal coordinates
along `S₄`, with a metric that is a product on the ends, perturbations on the ends that descend to
the quotients by the groups of classes, and an orthogonal almost complex structure that restricts on
the ends to the translation invariant ones of `a` and `b`.  Data `a` and `b` exist where the ends
satisfy the `φᵢ`-non-integral condition (`FarTopology.Excision.nonempty_twistedFloerData`).  On the
product of `ℝ` and the manifold of `a`, data `a` whose charts are conical along the link and have
convex domains give such data from `a` to `a` (`GaugeAnalysis.ExcisionCylinderDatum.cylinderDatum`).

See more: kronheimer-mrowka-unknot-detector p.65 ; kronheimer-mrowka-unknot-detector p.20
Convention: `P` is given by the surface `w₄` dual to `w₂(P)`, moduli by marked connections for `(W, w₄)`; the `φᵢ`-non-integral condition is not asked but what it gives, of `a`, `b`: irreducibility and a free action; convex charts frame every bundle; ends before `-1`, after `1`; normal coordinates by `w ↦ w²`. -/
structure CobordismData [T2Space W] [IsManifold (𝓡 4) ∞ W] (a : TwistedFloerData L φ)
    (b : TwistedFloerData L' φ') (left : ℝ × L.Y → W) (right : ℝ × L'.Y → W) (S₄ w₄ : Set W)
    (φ₄ : AddSubgroup (signClasses W)) where
  /-- The bifold structure. -/
  atlas : BifoldAtlas 4 (𝓡 4) W S₄
  /-- It is in normal coordinates of the pair along the singular surface. -/
  isConical : ∀ p ∈ S₄, atlas.IsConicalAt p
  /-- It is oriented. -/
  isOriented : atlas.IsOriented
  /-- Its charts are defined on convex sets. -/
  isConvex : ∀ i, Convex ℝ (atlas.domain i)
  /-- The metric. -/
  metric : BifoldMetric atlas
  /-- The end at `-∞`. -/
  leftEnd : CylindricalEnd metric a.metric left (Iio (-1))
  /-- The end at `+∞`. -/
  rightEnd : CylindricalEnd metric b.metric right (Ioi 1)
  /-- The two half cylinders are ends: disjoint and closed far out, with a compact part between. -/
  isEndPair : CobordismData.IsEndPair left right
  /-- The set `w₄` is a closed smooth surface with boundary on the singular surface `S₄`. -/
  isSurface : Supplements.IsSurfaceLocus S₄ w₄
  /-- The surface dual to `w₂` meets the ends in their curves. -/
  meetsInCurves : CobordismData.MeetsInCurves left right w₄ L.curve L'.curve
  /-- The classes restrict into the group of the left end. -/
  classes_left : ∀ s ∈ φ₄, ∃ s₀ ∈ φ, CobordismData.IsRestriction (fun y => left (-2, y)) s s₀
  /-- And onto it. -/
  surjective_left : ∀ s₀ ∈ φ, ∃ s ∈ φ₄, CobordismData.IsRestriction (fun y => left (-2, y)) s s₀
  /-- They restrict into the group of the right end. -/
  classes_right : ∀ s ∈ φ₄, ∃ s₀ ∈ φ', CobordismData.IsRestriction (fun y => right (2, y)) s s₀
  /-- And onto it. -/
  surjective_right : ∀ s₀ ∈ φ', ∃ s ∈ φ₄, CobordismData.IsRestriction (fun y => right (2, y)) s s₀
  /-- The perturbation on the left end. -/
  leftTerm : EndTerm a.atlas L.curve
  /-- The perturbation on the right end. -/
  rightTerm : EndTerm b.atlas L'.curve
  /-- The additional perturbation on the left descends to the quotient. -/
  isInvariant_left : IsInvariantPerturbation φ leftTerm.auxiliary
  /-- So does the one on the right. -/
  isInvariant_right : IsInvariantPerturbation φ' rightTerm.auxiliary
  /-- The almost complex structure. -/
  complexField : ComplexField metric
  /-- It restricts to that of `a`. -/
  hasField_left : leftEnd.HasField complexField a.field
  /-- It restricts to that of `b`. -/
  hasField_right : rightEnd.HasField complexField b.field

namespace CobordismData

variable [T2Space W] [IsManifold (𝓡 4) ∞ W] {a : TwistedFloerData L φ}
  {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
  {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
  (c : MarkedConnection X.atlas univ w₄)

open Classical in
/-- The self-dual perturbation term of the equation at the form `B` on the bundle of a connection
`c` from `α` to `β`: half the terms of the two ends, at the slices of `B`.  It is `0` if `c` does
not tend to `α` and `β`. -/
def perturb (B : FrameOneForm X.atlas) : FrameTwoForm X.atlas :=
  if Supplements.IsBetween X.leftEnd X.rightEnd α β c then
    CobordismData.endsPerturbation X.leftEnd X.rightEnd c.bundle
      (fun t => X.leftTerm.term a.metric a.perturbation α.spin (perturb.earlyDistance t)
        (X.leftEnd.slice B t))
      fun t => X.rightTerm.term b.metric b.perturbation β.spin (perturb.lateDistance t)
        (X.rightEnd.slice B t)
  else 0

/-- The connection `c` is an instanton from `α` to `β`: it tends to them exponentially at the two
ends and solves the perturbed anti-self-duality equation `F⁺ + V = 0`.  If `α` and `β` are critical
and `W` has no closed components, the instantons on one bundle up to isomorphism are the solutions
`A₀ + u` with `u` in `L²₅` up to gauge transformations of determinant one:
`RefinedNotions.exists_bijective_smoothModuli`.

Between critical points, for `W` without closed components, these are the solutions in the space
`A_o + L²_k` of the source, `k ≥ 3`, up to gauge transformations of class `L²_{k+1}`.  Such a gauge
transformation carries each solution to an instanton:
`FarTopology.Excision.CobordismData.IsSobolevSolution.exists_isSobolevGauge`.  Each instanton is a
solution of this kind, for a connection `A_o` constant on the ends:
`FarTopology.Excision.CobordismData.IsInstanton.exists_isSobolevSolution`.  Two instantons are
isomorphic exactly if a gauge transformation carries one to the other:
`FarTopology.Excision.exists_isIso_iff`.

See more: kronheimer-mrowka-unknot-detector p.65 ; kronheimer-mrowka-unknot-detector p.36 ; kronheimer-mrowka-unknot-detector p.38
Convention: the marked connection `c` is smooth, as solutions are up to gauge, and `P'` is its bundle, with `w₂` dual to `w₄`; the condition `A - A_o ∈ L²_k` of `C_k(P', A_o)` is taken as exponential decay to `α`, `β` with all derivatives, which solutions have at non-degenerate limits after a gauge transformation; the moduli spaces are the same, `RefinedNotions.exists_bijective_smoothModuli`. -/
def IsInstanton : Prop :=
  IsInstanton.Solves X.leftEnd X.rightEnd α β c (X.perturb α β c c.form)

/-- The weighted Sobolev space `exp (-ε t) L²₅` of 1-forms with values in the adjoint bundle of `c`:
the completion of the smooth 1-forms with compact support in the norm of `exp (ε t) u` in `L²₅`,
where `t` is the time on the two ends.  In dimension four its elements are 1-forms of class `C²`.
The norm is taken over the compact parts of the charts and the half cylinders on these, finitely
many of which cover `W`.  Over an end where the connection has a limit, its bundle is the pull-back
of the bundle of the limit.  So the frames of the charts do not turn with time there, and the norm
is equivalent to that of `L²_(k,A₀)`, which is taken with the derivatives of `A₀`.  For a connection
with limits on the ends it is the completion in the norm `∑ ∫ |∇^l (exp (ε t) u)|²` with covariant
derivatives: `FarTopology.Excision.CobordismData.mem_variations_iff_covDeriv`.

See more: kronheimer-mrowka-unknot-detector p.35 ; kronheimer-mrowka-unknot-detector p.63 ; kronheimer-mrowka-unknot-detector p.21 ; kronheimer-mrowka-unknot-detector p.33
Convention: the spaces (11) for `k = 5`, as functions: limits at every point; the norm is taken in the frames of the charts, over compact parts and half cylinders on these, finitely many of which cover; for `c` from `α` to `β` these do not turn on the ends, so it is equivalent to that of the model connection. -/
def variations (ε : ℝ) : Set (FrameOneForm X.atlas) :=
  weightedForms X.leftEnd X.rightEnd c.bundle ε

/-- The weighted Sobolev space `exp (-ε t) L²₄` of pairs of a section of the adjoint bundle of `c`
and a self-dual 2-form with values in it: the completion of the smooth pairs with compact support.
In dimension four its elements are of class `C¹`. For a connection with limits on the ends it is the
completion in the norm with covariant derivatives:
`FarTopology.Excision.CobordismData.mem_values_iff_covDeriv`.

See more: kronheimer-mrowka-unknot-detector p.35 ; kronheimer-mrowka-unknot-detector p.62 ; kronheimer-mrowka-unknot-detector p.21 ; kronheimer-mrowka-unknot-detector p.33
Convention: `k - 1 = 4`, one derivative less than for the variations, with their norm, in the frames of the charts: for `c` from `α` to `β` these do not turn on the ends, so that it is equivalent to that of `∇_A`; a self-dual 2-form is the real form of a `(0,2)`-form and a multiple of the Kähler form. -/
def values (ε : ℝ) : Set (FrameZeroForm X.atlas × FrameTwoForm X.atlas) :=
  weightedValues X.leftEnd X.rightEnd c.bundle ε

/-- The linearised operator with gauge fixing at a connection `c` of the configuration space of the
connections from `α` to `β`, the sum of `-d*` and the linearised equation `d⁺ + DV`, from the
Sobolev space `exp (-ε t) L²₅` to `exp (-ε t) L²₄`.  It is given by this formula on smooth 1-forms
and is extended by continuity: at every element of the Sobolev space its value is the only limit of
the images of smooth 1-forms, `FarTopology.Excision.CobordismData.isLimitImage_iff_eq_linearised`.

See more: kronheimer-mrowka-unknot-detector p.33 ; kronheimer-mrowka-unknot-detector p.62 ; standard
Convention: `V` is `0` unless `c` tends to `α` and `β`; its derivative along a smooth form is directional; the extension is made in class `C¹`, which contains the spaces of all weights `ε`, and is `0` at a form without a unique value; `-d* u` comes first; values off the chart domains are `0`. -/
def linearised (u : FrameOneForm X.atlas) : FrameZeroForm X.atlas × FrameTwoForm X.atlas :=
  extendForms c.bundle (linearised.operator X.metric c.form (X.perturb α β c)) u

/-- The operator `(1 - s/2) D - (s/2) I D I` for a function `s` of the points of `W`, where `D` is
the linearised operator with its self-dual summand doubled: it is `D` where `s` is `0` and its
complex linear part where `s` is `1`.  So the homotopy ends at a complex linear operator, by
`GaugeAnalysis.Excision.deformed_one_oneFormI`.  With this scale the symbol of `D` is complex linear,
and on the ends `D` is `d/dt` plus the extended Hessian, as for the operators that orient critical
points.

The source takes the standard homotopy from `D` to `∂̄_c + ∂̄_c*`.  Both orient the determinant line
of `D` in the same way.  Over a closed bifold `W` exactly one orientation of this line is given by
the complex orientation at the end of this homotopy, carried back to `D`, and also by the one at the
end of the standard homotopy:
`FarTopology.Excision.CobordismData.existsUnique_orientation_of_isEmpty`.  Where both ends have
points and `c` leads from one oriented critical point to another, each framing of `D` has one sign
by this homotopy and the same sign by the standard one:
`FarTopology.Excision.CobordismData.eventually_exists_hasCarriedSign_iff`.  The source has no other
case, as each end of its cobordisms contains a non-integral surface.

See more: kronheimer-mrowka-unknot-detector p.62
Convention: the complex operator at the end of the homotopy is taken to be the complex linear part of `D`; doubling a summand of the target changes no kernel and no index. -/
def deformed (s : W → ℝ) (u : FrameOneForm X.atlas) :
    FrameZeroForm X.atlas × FrameTwoForm X.atlas :=
  let D := fun u => deformed.doubled (X.linearised α β c u)
  let v := D u
  let v' := X.complexField.valueI (D (X.complexField.oneFormI u))
  (fun i z => (1 - s (X.atlas.chart i z) / 2) • v.1 i z - (s (X.atlas.chart i z) / 2) • v'.1 i z,
    fun i z μ ν => (1 - s (X.atlas.chart i z) / 2) • v.2 i z μ ν -
      (s (X.atlas.chart i z) / 2) • v'.2 i z μ ν)

/-- The instanton has index `d`: for all small weights `ε > 0` the linearised operator has a framing
with `d` more equations than unknowns.  Equivalently `d` is its Fredholm index, the dimension of the
kernel minus that of the cokernel (`FarTopology.Excision.CobordismData.hasIndex_iff_fredholm`).
Between critical points, whatever the small weight, it is the index of the operator from `L²_(k+1)`
to `L²_k` without a weight, for each `k`
(`FarTopology.Excision.CobordismData.hasIndex_iff_sobolev`).

See more: kronheimer-mrowka-unknot-detector p.65 ; standard
Convention: one weight on the whole cobordism, which gives the usual index when the two limits are non-degenerate. -/
def HasIndex (d : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasIndex.Framed (X.linearised α β c) (X.variations c ε) (X.values c ε)
    (oneFormEvals X.atlas) d

/-- The instanton is regular: for all small weights the linearised operator is onto, with a finite
dimensional kernel that evaluations at points separate. Between critical points this says that the
operator from `L²_(k+1)` to `L²_k` without a weight is onto:
`FarTopology.Excision.CobordismData.isRegular_iff_onto_sobolev`. -/
def IsRegular : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLinearOn (X.linearised α β c) (X.variations c ε) (X.values c ε) ∧
    ∃ f : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
      f.m = 0 ∧ f.IsFraming (X.linearised α β c) (X.variations c ε) (X.values c ε)
        (oneFormEvals X.atlas)

/-- The perturbation of the cobordism is `d`-good: the moduli spaces `M_{d'}` of instantons between
critical points are regular for all dimensions `d' ≤ d`. On the standard cobordism of an excision
any data become 1-good when the terms on the two ends are changed
(`FarTopology.Excision.CobordismData.exists_isGood_withTerms`).

See more: kronheimer-mrowka-tait-colorings-instanton p.18 ; kronheimer-mrowka-tait-colorings-instanton p.22 ; kronheimer-mrowka-unknot-detector p.65
Convention: the critical points of the two ends are non-degenerate too: the data `a` and `b` contain this, with their good perturbations; the moduli spaces are those of a cobordism, whose dimension at an instanton is the index; a regular operator is onto and, being Fredholm, has a kernel of finite dimension. -/
def IsGood (d : ℤ) : Prop :=
  ∀ (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
    (c : MarkedConnection X.atlas univ w₄),
    α.form ∈ criticalForms a.metric a.perturbation α.spin →
      β.form ∈ criticalForms b.metric b.perturbation β.spin →
        X.IsInstanton α β c → RegularUpTo d (X.HasIndex α β c) (X.IsRegular α β c)

/-- The switch at the parameter `r` with the stretch `T`: one before the time `T (2 r - 1) - 1`
and zero after the time `T (2 r - 1)`, the time being `0` between the ends. -/
def switch (T r : ℝ) (m : W) : ℝ :=
  Real.smoothTransition
    (-(endTime left (Iio (-1)) m + endTime right (Ioi 1) m + T * (1 - 2 * r)))

/-- The framing of a critical point of `a` moved to the time `-T` on the left end. -/
def placeEarly (T : ℝ) (f : Border (PairPaths a.atlas) (PairPaths a.atlas)) :
    Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas) :=
  carryBorder
    (fun v => endsForm X.leftEnd X.rightEnd c.bundle (placeEarly.moved T v) 0)
    (fun u => placeEarly.back T (X.leftEnd.oneFormPath u)) f

/-- The framing of a critical point of `b` moved to the time `T` on the right end. -/
def placeLate (T : ℝ) (f : Border (PairPaths b.atlas) (PairPaths b.atlas)) :
    Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas) :=
  carryBorder
    (fun v => endsForm X.leftEnd X.rightEnd c.bundle 0 (placeLate.moved T v))
    (fun u => placeLate.back T (X.rightEnd.oneFormPath u)) f

/-- The instanton `c` of index zero from `p` to `q` has the sign `σ`: for all small weights and then
all large `T`, when the switch runs from the time `-T` to the time `T`, the framing of `p` placed
early is carried to a complex framing of the complex linear operator on the cobordism followed by
that of `q` placed late, with the sign `σ`.

Equivalently, `σ` compares the orientation of the determinant line that the framing of `p` gives,
carried along continuously, with the one that the complex framing and the framing of `q` give:
`FarTopology.Excision.CobordismData.isInstantonSign_iff_exists_ray`. Where both ends have points, a
regular instanton of index zero has exactly one sign, and it is `1` or `-1`:
`FarTopology.Excision.CobordismData.exists_isInstantonSign_iff`. The standard homotopy of the source
to `∂̄_c + ∂̄_c*` gives it the same sign:
`FarTopology.Excision.CobordismData.isInstantonSign_iff_isStandardSign`.

See more: kronheimer-mrowka-unknot-detector p.63 ; kronheimer-mrowka-unknot-detector p.65
Convention: the framing of the start is placed first and that of the finish after the complex one. -/
def IsInstantonSign (p : a.OrientedPoint) (q : b.OrientedPoint) (σ : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ f : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
      f.IsComplexFraming (X.deformed p.connection q.connection c fun _ => 1)
          X.complexField.oneFormI X.complexField.valueI
          (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas) ∧
        ∀ᶠ T in atTop,
          TransportSign (fun r => X.deformed p.connection q.connection c (switch (left := left)
              (right := right) T r))
            (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas)
            (X.placeEarly c T p.framing) (f.append (X.placeLate c T q.framing)) σ

/-- The point `O` of the moduli space modulo `φ₄` is that of an instanton of index zero from the
connection of `p` to that of `q`, with the sign `σ`. -/
def IsCounted (p : a.OrientedPoint) (O : Set (MarkedConnection X.atlas univ w₄))
    (q : b.OrientedPoint) (σ : ℤ) : Prop :=
  ∃ c : MarkedConnection X.atlas univ w₄,
    X.IsInstanton p.connection q.connection c ∧ X.HasIndex p.connection q.connection c 0 ∧
      O = {c' | X.leftEnd.IsAsymptotic c' p.connection (Iic (-2)) ∧
        ∃ τ, IsTwistedIso φ₄ c c' τ} ∧
      X.IsInstantonSign c p q σ

/-- The chain map of the cobordism `(W, S, P)` with the group `φ` and the almost complex
structure: an oriented critical point goes to the signed sum of the far ends of the instantons of
index zero that start at it, counted up to isomorphism in the enlarged gauge group. For the standard
cobordism of an excision and good data it is a chain map
(`FarTopology.Excision.isChainMap_of_isGood`), and the two cobordisms of an excision in turn give
each cycle back, up to a boundary (`FarTopology.Excision.exists_chainMap_chainMap_eq_add`).

See more: kronheimer-mrowka-unknot-detector p.65
Convention: as for the differential, the count is made at one connection of the class and an ill-defined or infinite count gives `0`, which compactness and the orientation theory exclude for good data. -/
def chainMap : a.Chain →+ b.Chain :=
  countHom TwistedFloerData.SamePoint TwistedFloerData.SamePoint X.IsCounted

open Classical in
/-- The map on homology of the cobordism, `I(W, S, P)^φ`. The class of a cycle goes to the class of
its image (`GaugeAnalysis.Excision.inducedMap_apply`).

See more: kronheimer-mrowka-unknot-detector p.65
Convention: it is `0` unless the chain map carries cycles to cycles and boundaries to boundaries. -/
def inducedMap : a.homology ⟶ b.homology :=
  if h : a.differential.ker ≤ b.differential.ker.comap X.chainMap ∧
      a.differential.range ≤ b.differential.range.comap X.chainMap then
    AddCommGrpCat.ofHom (QuotientAddGroup.map _ _
      ((X.chainMap.comp a.differential.ker.subtype).codRestrict b.differential.ker
        fun z => h.1 z.2)
      fun _ hz => h.2 hz)
  else 0

/-- The homomorphism `f` of the complexes of `a` and `b` is a chain map: it commutes with their
differentials and keeps the canonical mod 2 grading. The map of the standard cobordism of an
excision is one, for good data: `FarTopology.Excision.isChainMap_of_isGood`.

See more: kronheimer-mrowka-unknot-detector p.65 ; entries p.1830 ; standard
Convention: the complexes carry no degrees by integers, only the parities, as in the source, so a chain map is one homomorphism, with the law that even chains go to even ones and odd chains to odd ones. -/
def IsChainMap (f : a.Chain →+ b.Chain) : Prop :=
  Supplements.IsGradedMap (Supplements.parityPart a) (Supplements.parityPart b)
    a.differential b.differential f

end CobordismData

end FarTopology.Excision

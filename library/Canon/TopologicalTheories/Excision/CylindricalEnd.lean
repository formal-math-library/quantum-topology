/-
Bifold cobordisms near their cylindrical ends, and the operators that orient their moduli spaces.
-/
import Canon.InstantonFloer.Webs.Cobordism

/-!
# Cylindrical ends and almost complex structures of a 4-dimensional bifold

A cobordism with cylindrical ends is a 4-dimensional bifold in which half lines times the end
3-dimensional bifolds sit as product pieces.  A function and a 1-form on such a piece are a path of
pairs on the 3-dimensional bifold, and so are a function and a self-dual 2-form, through the
components of the 2-form with one index in time.  An orthogonal almost complex structure `J` of
the 4-dimensional bifold makes 1-forms and pairs of a function and a self-dual 2-form complex
vector spaces, `Λ^{0,1}` and `Λ^{0,0} ⊕ Λ^{0,2}` tensored with the adjoint bundle.

## Main definitions

* `FarTopology.Excision.CylindricalEnd`: a product piece over a half line.
* `FarTopology.Excision.endsForm`: a function and a self-dual 2-form supported in the two ends.
* `FarTopology.Excision.EndTerm`: a perturbation on an end, switched on away from the compact part.
* `FarTopology.Excision.ComplexField`: orthogonal almost complex structures, with their actions
  `FarTopology.Excision.ComplexField.oneFormI` and `FarTopology.Excision.ComplexField.valueI`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace FarTopology.Excision

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ w₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S w : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S}

/-- The self-dual part `(β + *β) / 2` of a 2-form in oriented 4-dimensional charts. -/
def selfDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {V : Type*} [TopologicalSpace V] [ChartedSpace H V] {R : Set V}
    {B : BifoldAtlas 4 I V R} (g : BifoldMetric B) (β : FrameTwoForm B) : FrameTwoForm B :=
  fun i z μ ν => (2 : ℝ)⁻¹ • (β i z μ ν +
    (2 * Real.sqrt (g.gram i z).det)⁻¹ • ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (g.gram i z μ a * g.gram i z ν b *
        (Matrix.of fun j k => if ![a, b, c, d] j = k then (1 : ℝ) else 0).det) • β i z c d)

/-- The set `T` of times is a half line, and over it the map `collar` embeds `T` times the
3-dimensional bifold in the 4-dimensional one: the charts given by `index` are products with the
charts of the former and the metric is the product metric `dt² + g₃`.

See more: kronheimer-mrowka-unknot-detector p.37
Convention: one end, a product piece over a half line, `M` its bifold: `InstantonWeb.ProductEnd` carried by a collar into a manifold charted on 4-space, which that notion does not allow. That two ends are disjoint, closed far out, with a compact part between, is asked of `CobordismData`. -/
structure CylindricalEnd (g : BifoldMetric A) (g₃ : BifoldMetric A₃) (collar : ℝ × M → W)
    (T : Set ℝ) where
  /-- The product charts. -/
  index : A₃.Index → A.Index
  /-- They are distinct for distinct charts. -/
  index_injective : Function.Injective index
  /-- The piece is embedded. -/
  injOn : InjOn collar (T ×ˢ univ)
  /-- Their axes. -/
  axes_index : ∀ i, A.axes (index i) = (A₃.axes i).map (Fin.succEmb 3)
  /-- Their domains. -/
  domain_index : ∀ i, A.domain (index i) = {z | z 0 ∈ T ∧ spacePart z ∈ A₃.domain i}
  /-- They are products. -/
  chart_index : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i,
    A.chart (index i) (timeCons t x) = collar (t, A₃.chart i x)
  /-- The metric is the product metric. -/
  gram_index : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i,
    g.gram (index i) (timeCons t x) = productGram (g₃.gram i x)
  /-- The times form a half line. -/
  isHalfLine : ∃ r, T = Iio r ∨ T = Ioi r

namespace CylindricalEnd

variable {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ}
  (e : CylindricalEnd g g₃ collar T)

/-- The part of the 4-manifold that the end fills. -/
def image (_ : CylindricalEnd g g₃ collar T) : Set W := collar '' (T ×ˢ univ)

/-- The spatial part of a 1-form at the time `t`. -/
def slice (u : FrameOneForm A) (t : ℝ) : FrameOneForm A₃ :=
  fun i x μ => u (e.index i) (timeCons t x) μ.succ

/-- The time part and the spatial part of a 1-form on the end, as a path of pairs. -/
def oneFormPath (u : FrameOneForm A) (t : ℝ) : FramePair A₃ :=
  (fun i x => u (e.index i) (timeCons t x) 0, e.slice u t)

/-- A function and the components with one time index of a 2-form on the end, as a path. -/
def valuePath (v : FrameZeroForm A × FrameTwoForm A) (t : ℝ) : FramePair A₃ :=
  (fun i x => v.1 (e.index i) (timeCons t x),
    fun i x μ => v.2 (e.index i) (timeCons t x) 0 μ.succ)

/-- On the end the marked connection `c` lives on the pull-back of the marked bundle of `α`, and
its time part and the difference of its spatial part with `α` are exponentially small on the far
part `T'`. -/
def IsAsymptotic (c : MarkedConnection A univ w₄) (α : MarkedConnection A₃ univ w) (T' : Set ℝ) :
    Prop :=
  (∀ i j x y, A₃.IsRegularPoint i x → A₃.IsRegularPoint j y →
      A₃.chart i x = A₃.chart j y → ∀ t ∈ T,
        c.bundle.transition (e.index i) (e.index j) (timeCons t x) (timeCons t y) =
          α.bundle.transition i j x y) ∧
    (∀ p ∈ α.spin.pieces, (e.index p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2}) ∈ c.spin.pieces) ∧
    (∀ p ∈ α.spin.pieces, ∀ q ∈ α.spin.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A₃.chart p.1 x = A₃.chart q.1 y → ∀ t ∈ T,
        c.spin.lift (e.index p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2})
            (e.index q.1, {z | z 0 ∈ T ∧ spacePart z ∈ q.2}) (timeCons t x) (timeCons t y) =
          α.spin.lift p q x y) ∧
    IsExpSmall T' fun t => e.oneFormPath c.form t - ((0 : FrameZeroForm A₃), α.form)

end CylindricalEnd

/-- The data of the perturbation on an end, as functions of the distance `s` from the compact
part: a cut-off function that is `0` near `s = 0` and `1` for `s ≥ 1` for the perturbation of the
end, and a bump function supported in `[0, 1]` for an additional perturbation.

See more: kronheimer-mrowka-unknot-detector p.38
Convention: `s` is the distance into the end, `φ = cutoff`, `ψ = bump`, `π′ = auxiliary`; the perturbation `π` is that of the end's own data, and `EndTerm.term` forms the combination (17) from them in the equation of `CobordismData.IsInstanton`. -/
structure EndTerm (A₃ : BifoldAtlas 3 (𝓡 3) M S) (w : Set M) where
  /-- The factor of the perturbation of the end. -/
  cutoff : ℝ → ℝ
  /-- The factor of the additional perturbation. -/
  bump : ℝ → ℝ
  /-- The additional perturbation. -/
  auxiliary : Perturbation A₃ univ w
  /-- Both factors are smooth. -/
  contDiff : ContDiff ℝ ∞ cutoff ∧ ContDiff ℝ ∞ bump
  /-- The cut-off vanishes near the compact part. -/
  cutoff_near : ∃ δ > 0, ∀ s ≤ δ, cutoff s = 0
  /-- The bump vanishes up to the compact part. -/
  bump_near : ∀ s ≤ 0, bump s = 0
  /-- Beyond the distance `1` only the perturbation of the end is left. -/
  far : ∀ s, 1 ≤ s → cutoff s = 1 ∧ bump s = 0

/-- The perturbation term at the distance `s` at the connection `B` of the slice. -/
def EndTerm.term (η : EndTerm A₃ w) (g₃ : BifoldMetric A₃) (π : Perturbation A₃ univ w)
    {P : BifoldBundle A₃} (L : SpinLift P (univ \ (S ∪ w))) (s : ℝ) (B : FrameOneForm A₃) :
    FrameOneForm A₃ :=
  η.cutoff s • π.gradient g₃ L B + η.bump s • η.auxiliary.gradient g₃ L B

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  {S' : Set M'} {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g : BifoldMetric A} {g₃ : BifoldMetric A₃}
  {g₃' : BifoldMetric A₃'} {collar : ℝ × M → W} {collar' : ℝ × M' → W}

/-- The pair `v` of a section and a self-dual 2-form vanishes off the two ends and reads as the
paths `p` and `p'` on them. -/
def IsEndsForm (e : CylindricalEnd g g₃ collar (Iio (-1)))
    (e' : CylindricalEnd g g₃' collar' (Ioi 1)) (P : BifoldBundle A)
    (p : ℝ → FramePair A₃) (p' : ℝ → FramePair A₃')
    (v : FrameZeroForm A × FrameTwoForm A) : Prop :=
  P.IsZeroForm v.1 ∧ P.IsTwoForm v.2 ∧
    (∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) ∧
    (∀ i, ∀ z ∈ A.domain i, A.chart i z ∉ collar '' (Iio (-1) ×ˢ univ) →
      A.chart i z ∉ collar' '' (Ioi 1 ×ˢ univ) → v.1 i z = 0 ∧ v.2 i z = 0) ∧
    (∀ i, ∀ t < (-1 : ℝ), ∀ x ∈ A₃.domain i, (e.valuePath v t).1 i x = (p t).1 i x ∧
      (e.valuePath v t).2 i x = (p t).2 i x) ∧
    ∀ i, ∀ t > (1 : ℝ), ∀ x ∈ A₃'.domain i, (e'.valuePath v t).1 i x = (p' t).1 i x ∧
      (e'.valuePath v t).2 i x = (p' t).2 i x

open Classical in
/-- The extension by zero of values of the operators from the two ends: the pair of a section and
a self-dual 2-form, a value of the deformation operator, that reads as the paths `p` and `p'` on
the ends and vanishes off them.  The charts of `A` orient the 4-dimensional bifold, so all of them
have the same self-dual forms.  The values are handed over as they are, so the perturbation
`P⁺(dt ∧ V)` of the equation on an end is the extension of the half `V / 2`.  The two paths
determine it.  The value is `0` when there is no such pair, as when the paths do not vanish near the
compact part, and also when the two ends meet or the charts give no orientation.

See more: standard ; kronheimer-mrowka-unknot-detector p.33
Convention: values of `D_A` lie in `Λ⁰ ⊕ Λ⁺`, extended by zero unchanged, self-dual forms by their parts with one time index, so `P⁺(dt ∧ V)` extends `V/2`; perturbations have no `Λ⁰` part; `0` unless the charts orient the 4-manifold and one pair fits: disjoint ends, smooth paths zero near the compact part. -/
def endsForm (e : CylindricalEnd g g₃ collar (Iio (-1)))
    (e' : CylindricalEnd g g₃' collar' (Ioi 1)) (P : BifoldBundle A)
    (p : ℝ → FramePair A₃) (p' : ℝ → FramePair A₃') : FrameZeroForm A × FrameTwoForm A :=
  if h : (A.IsOriented ∧ Disjoint e.image e'.image) ∧ ∃! v, IsEndsForm e e' P p p' v then
    h.2.choose else 0

variable (g) in
/-- An almost complex structure of the bifold that is orthogonal for the metric and induces the
orientation of the atlas, given by its matrices in the orbifold charts.  Invariance under the
changes of charts makes the singular surface a complex curve.

See more: kronheimer-mrowka-unknot-detector p.62 ; kronheimer-mrowka-unknot-detector p.65
Convention: `J` is taken smooth in the orbifold charts, orthogonal, and positive: it induces the orientation of the charts, as self-dual forms need on the oriented 4-manifold; commuting with the local groups and changes of charts says that the singular surface is almost complex. -/
structure ComplexField where
  /-- The matrices. -/
  toFun : A.Index → Coord 4 → Matrix (Fin 4) (Fin 4) ℝ
  /-- They are smooth up to the singular set. -/
  contDiffOn_toFun : ∀ i μ ν, ContDiffOn ℝ ∞ (fun z => toFun i z μ ν) (A.domain i)
  /-- The square is `-1`. -/
  square : ∀ i, ∀ z ∈ A.domain i, toFun i z * toFun i z = -1
  /-- It is orthogonal. -/
  orthogonal : ∀ i, ∀ z ∈ A.domain i, (toFun i z).transpose * g.gram i z * toFun i z = g.gram i z
  /-- It induces the orientation of the charts: no basis `(v, J v, u, J u)` is negative. -/
  positive : ∀ i, ∀ z ∈ A.domain i, ∀ v u : Fin 4 → ℝ,
    0 ≤ (Matrix.of ![v, (toFun i z).mulVec v, u, (toFun i z).mulVec u]).det
  /-- Changes of charts carry the matrices into each other. -/
  comm_lift : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U,
    InstantonWeb.jacobian ψ r * toFun i r = toFun j (ψ r) * InstantonWeb.jacobian ψ r

namespace ComplexField

variable (J : ComplexField g)

/-- The complex structure `u ↦ -u ∘ J` on 1-forms. -/
def oneFormI (u : FrameOneForm A) : FrameOneForm A :=
  fun i z μ => -∑ ν, J.toFun i z ν μ • u i z ν

/-- The complex structure on pairs of a function `h` and a self-dual 2-form `β` which makes the
symbol of the deformation operator complex linear:
`(h, β) ↦ (-⟨β, Ω⟩, h Ω - (β(J ·, ·) + β(·, J ·)) / 2)`, where `Ω(u, v) = g(J u, v)` is the Kähler
form and `⟨Ω, Ω⟩ = 1`. -/
def valueI (v : FrameZeroForm A × FrameTwoForm A) : FrameZeroForm A × FrameTwoForm A :=
  (fun i z => -((4 : ℝ)⁻¹ • ∑ μ, ∑ α, ∑ β,
      ((g.gram i z)⁻¹ μ α * J.toFun i z β μ) • v.2 i z α β),
    fun i z μ ν => ((J.toFun i z).transpose * g.gram i z) μ ν • v.1 i z -
      (2 : ℝ)⁻¹ • ∑ α, (J.toFun i z α μ • v.2 i z α ν + J.toFun i z α ν • v.2 i z μ α))

end ComplexField

variable (A) in
/-- The linear forms that evaluate a 1-form at a point of a chart. -/
def oneFormEvals : Set (FrameOneForm A → ℝ) :=
  {q | ∃ (i : A.Index) (z : Coord 4) (b : Fin 4 → End3), z ∈ A.domain i ∧
    q = fun u => ∑ μ, innerEnd (u i z μ) (b μ)}

end FarTopology.Excision

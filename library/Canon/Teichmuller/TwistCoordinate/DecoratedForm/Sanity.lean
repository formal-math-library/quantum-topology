/-
Tests for the Weil–Petersson form on decorated Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.DecoratedFormula
import Canon.Lemmas.FurtherTheory.DecoratedKahler
import Canon.Lemmas.FurtherTheory.DecoratedTorusForm
import Canon.Lemmas.Teichmuller.LambdaTwoForm
import Canon.Teichmuller.TwistCoordinate.DecoratedForm
import Canon.Teichmuller.TwoFormPullback

/-!
# Tests for the Weil–Petersson form on decorated Teichmüller space

The pullback exists for every triangulation of a punctured surface and is one form.  It is the
Kähler form of the Weil–Petersson metric, `-1/2` times the imaginary part of the Petersson product
of quadratic differentials: this is Wolpert's theorem, for every pants decomposition.  One pants
decomposition is enough to characterise it.  In the Fenchel–Nielsen coordinates of any pants
decomposition it is the pullback in the usual sense, along the map of lambda lengths to lengths and
twists; it vanishes on the directions of the fibres, in which only the horocycles move; it is
natural: a map of decorated space over the identity of Teichmüller space, such as a change of the
horocycles, or another triangulation oriented alike, carries it to itself; mapping classes that keep
the orientation carry it to itself; and it changes its sign with the orientation.  On the
once-punctured torus, at lambda lengths `a, b, c`, it is `-4 / (a b)` on the first two unit vectors,
so that it is not zero.
-/

noncomputable section

namespace FurtherTheory.DecoratedFormSanity

open Teichmuller Topology Filter UpperHalfPlane FurtherNotions.WeilPetersson

/-! ### The two-form of an ideal triangulation -/

section TriangleTwoForm

variable {S F E : Type*} [TopologicalSpace S] [Fintype F]

/-- **The exchange form**: the two-form is minus that of the skew-adjacency matrix, which takes the
sides counterclockwise. -/
theorem triangleTwoForm_eq_neg_lambdaTwoForm [Fintype E] [DecidableEq E]
    (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) :
    triangleTwoForm T y v w = -lambdaTwoForm T y v w := by
  rw [lambdaTwoForm_eq_sum_side_wedges, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, dlogWedge, dlogWedge, dlogWedge]
  ring

/-- The form is alternating. -/
theorem triangleTwoForm_swap (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) :
    triangleTwoForm T y w v = -triangleTwoForm T y v w := by
  simp only [triangleTwoForm, dlogWedge, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- On the once-punctured torus, both of whose triangles list the edges counterclockwise in the
cyclic order `0, 1, 2`, each pair of consecutive edges contributes `-2 / (yᵢ yⱼ)`: at `(2, 3, 5)`
the three values are `-1/3`, `-2/15` and `-1/5`. -/
theorem triangleTwoForm_puncturedTorus :
    triangleTwoForm Surface.IdealTriangulation.puncturedTorus ![2, 3, 5] ![1, 0, 0] ![0, 1, 0] =
      -(1 / 3) ∧
    triangleTwoForm Surface.IdealTriangulation.puncturedTorus ![2, 3, 5] ![0, 1, 0] ![0, 0, 1] =
      -(2 / 15) ∧
    triangleTwoForm Surface.IdealTriangulation.puncturedTorus ![2, 3, 5] ![0, 0, 1] ![1, 0, 0] =
      -(1 / 5) := by
  have hside : ∀ f k, Surface.IdealTriangulation.puncturedTorus.side f k =
      Surface.IdealTriangulation.torusSide f k := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangleTwoForm, dlogWedge, Fin.sum_univ_two, hside,
      Surface.IdealTriangulation.torusSide] <;> norm_num

/-- Exchanging the two vectors changes the sign of a value. -/
theorem triangleTwoForm_puncturedTorus_swap :
    triangleTwoForm Surface.IdealTriangulation.puncturedTorus ![2, 3, 5] ![0, 1, 0] ![1, 0, 0] =
      1 / 3 := by
  rw [triangleTwoForm_swap, triangleTwoForm_puncturedTorus.1, neg_neg]

end TriangleTwoForm

section General

variable {S Sbar F E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {g n : ℕ}

/-- The lambda lengths of a decorated point for the arcs of a triangulation. -/
def lam (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace ι) (e : E) : ℝ :=
  x.lambdaLength (T.edgeSet e)

variable [Fintype E]

/-- **One form**: the pullback is determined at all decorated points and on all vectors. -/
theorem isDecoratedWeilPeterssonForm_unique (T : Surface.IdealTriangulation S F E)
    {ω ω' : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} (h : IsDecoratedWeilPeterssonForm T ω)
    (h' : IsDecoratedWeilPeterssonForm T ω') : ω = ω' :=
  h.unique h'

/-- **The pullback in the usual sense**: for every pants decomposition `c` with twists `τ` some map
sends the lambda lengths of every decorated point to the lengths and twists of the metric, both as
lengths, and the form is the pullback of `∑ dℓᵢ ∧ dτᵢ` along this map. -/
theorem isDecoratedWeilPeterssonForm_pullbackTwoForm (T : Surface.IdealTriangulation S F E)
    {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} (h : IsDecoratedWeilPeterssonForm T ω) {m : ℕ}
    {c : Fin m → C(Circle, S)} (hc : IsPantsSystem c) {aR aL : Fin m → C(Circle, S)}
    {τ : Fin m → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) :
    ∃ Φ : (E → ℝ) → Fin m → ℝ × ℝ, ∀ x : DecoratedSpace ι,
      (∀ i, Φ (lam T x) i = (FiniteAreaSpace.lengthFunction (c i) x.forget,
        twistLength (c i) (τ i) x.forget)) ∧
      DifferentiableAt ℝ Φ (lam T x) ∧
      ∀ v w, ω x v w = pullbackTwoForm Φ
        (fun _ v w => ∑ i, ((v i).1 * (w i).2 - (w i).1 * (v i).2)) (lam T x) v w := by
  obtain ⟨Ψ, hs, hΨ, -, h⟩ := h
  have e : ∀ x, Ψ x = lam T x := fun x => funext (hΨ x)
  refine ⟨fun u i => (FiniteAreaSpace.lengthFunction (c i) (Ψ.symm u).forget,
    twistLength (c i) (τ i) (Ψ.symm u).forget), fun x => ?_⟩
  obtain ⟨h2, h3⟩ := (h m c hc).2 aR aL τ hτ x
  have hΦ := hasFDerivAt_pi.2 fun i => (h2 i).1.hasFDerivAt.prodMk (h2 i).2.hasFDerivAt
  rw [← e]
  refine ⟨fun i => ?_, hΦ.differentiableAt, fun v w => ?_⟩
  · simp only [Ψ.left_inv (hs ▸ Set.mem_univ x)]
  · rw [h3, pullbackTwoForm, hΦ.fderiv]
    exact Finset.sum_congr rfl fun i _ => rfl

/-- **Naturality**: let `A` move decorated points over the identity of Teichmüller space, and let
it be the differentiable map `Φ` from the lambda lengths of `T` to those of `T'`, which orients the
surface as `T` does.  Then `A` pulls the form back to itself.  For one triangulation `A` rescales
the horocycles; with `A` the identity the two triangulations give one form. -/
theorem isDecoratedWeilPeterssonForm_natural {F' E' : Type*} [Fintype E']
    (T : Surface.IdealTriangulation S F E) (T' : Surface.IdealTriangulation S F' E')
    (hT : positiveCharts T' = positiveCharts T)
    {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ}
    {ω' : DecoratedSpace ι → (E' → ℝ) → (E' → ℝ) → ℝ}
    (h : IsDecoratedWeilPeterssonForm T ω) (h' : IsDecoratedWeilPeterssonForm T' ω')
    (A : DecoratedSpace ι → DecoratedSpace ι) (hA : ∀ x, (A x).forget = x.forget)
    (Φ : (E → ℝ) → E' → ℝ) (hΦ : ∀ x, Φ (lam T x) = lam T' (A x)) (x : DecoratedSpace ι)
    (hd : DifferentiableAt ℝ Φ (lam T x)) (v w : E → ℝ) :
    ω' (A x) (fderiv ℝ Φ (lam T x) v) (fderiv ℝ Φ (lam T x) w) = ω x v w := by
  obtain ⟨Ψ, hs, hΨ, ⟨m, c, hc⟩, h⟩ := h
  obtain ⟨Ψ', hs', hΨ', -, h'⟩ := h'
  obtain ⟨⟨aR, aL, τ, hτ⟩, h⟩ := h m c hc
  have e : ∀ x, Ψ x = lam T x := fun x => funext (hΨ x)
  have e' : ∀ x, Ψ' x = lam T' x := fun x => funext (hΨ' x)
  have h' := (h' m c hc).2 aR aL τ (hT ▸ hτ)
  have hev : (fun y => (Ψ.symm y).forget) =ᶠ[𝓝 (lam T x)] fun u => (Ψ'.symm (Φ u)).forget := by
    rw [← e]
    filter_upwards [Ψ.open_target.mem_nhds (Ψ.map_source (hs ▸ Set.mem_univ x))] with y hy
    have hy' : Φ y = Ψ' (A (Ψ.symm y)) := by rw [e', ← hΦ, ← e, Ψ.right_inv hy]
    rw [hy', Ψ'.left_inv (hs' ▸ Set.mem_univ _), hA]
  rw [(h aR aL τ hτ x).2, (h' (A x)).2, e, e', weilPeterssonPullback_congr c _ hev]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ f : FiniteAreaSpace S → ℝ,
      DifferentiableAt ℝ (fun u => f (Ψ'.symm u).forget) (Ψ' (A x)) → ∀ a : E → ℝ,
        fderiv ℝ (fun u => f (Ψ'.symm (Φ u)).forget) (lam T x) a =
          fderiv ℝ (fun u => f (Ψ'.symm u).forget) (lam T' (A x)) (fderiv ℝ Φ (lam T x) a) := by
    intro f hf a
    rw [e', ← hΦ x] at hf
    have e := fderiv_comp (lam T x) hf hd
    rw [show ((fun u => f (Ψ'.symm u).forget) ∘ Φ) = fun u => f (Ψ'.symm (Φ u)).forget from rfl,
      hΦ x] at e
    rw [e]
    rfl
  have h2 := (h' (A x)).1 i
  rw [key _ h2.1, key _ h2.1, key _ h2.2, key _ h2.2]

/-- **Mapping classes keep the form**: let the homeomorphism `m` keep the orientation of `T`, and
let `Φ` be its action on decorated space in the lambda lengths of `T`.  Then `Φ` pulls the form back
to itself. -/
theorem isDecoratedWeilPeterssonForm_mappingClass [Fintype F]
    (hS : Surface.IsPuncturedSurface ι g n) (hgn : 2 < 2 * g + n)
    (T : Surface.IdealTriangulation S F E) (m : S ≃ₜ S)
    (hm : positiveCharts T = positiveCharts (T.congr m))
    {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} (h : IsDecoratedWeilPeterssonForm T ω)
    (Φ : (E → ℝ) → E → ℝ) (hΦ : ∀ x : DecoratedSpace ι, Φ (lam T x) = lam T (x.map m))
    (x : DecoratedSpace ι) (hd : DifferentiableAt ℝ Φ (lam T x)) (v w : E → ℝ) :
    ω (x.map m) (fderiv ℝ Φ (lam T x) v) (fderiv ℝ Φ (lam T x) w) = ω x v w := by
  have hlam : ∀ x : DecoratedSpace ι, lam (T.congr m) (x.map m) = lam T x := fun x =>
    funext fun e => by
      rw [lam, lam, DecoratedSpace.lambdaLength, DecoratedSpace.lambdaLength, T.congr_edgeSet,
        DecoratedSpace.signedLength_map_image hS]
  have h' := isDecoratedWeilPeterssonForm_triangleTwoForm (ι := ι) hS hgn (T.congr m)
  have e := isDecoratedWeilPeterssonForm_natural (T.congr m) T hm h' h id (fun _ => rfl) Φ
    (fun y => by
      obtain ⟨z, rfl⟩ : ∃ z : DecoratedSpace ι, z.map m = y :=
        ⟨y.map m.symm, DecoratedSpace.map_symm_map hS m.symm y⟩
      rw [hlam, hΦ, id]) (x.map m) (by rwa [hlam]) v w
  rw [hlam, id] at e
  rw [e, h.unique (isDecoratedWeilPeterssonForm_triangleTwoForm hS hgn T)]
  exact congrArg (fun y => 2 * triangleTwoForm T y v w) (hlam x)

/-- **The fibres**: a direction in which only the horocycles move pairs to zero with every
vector. -/
theorem isDecoratedWeilPeterssonForm_fibre (T : Surface.IdealTriangulation S F E)
    {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} (h : IsDecoratedWeilPeterssonForm T ω)
    (x : ℝ → DecoratedSpace ι) (hx : ∀ s, (x s).forget = (x 0).forget) {v : E → ℝ}
    (hv : HasDerivAt (fun s => lam T (x s)) v 0) (w : E → ℝ) : ω (x 0) v w = 0 := by
  obtain ⟨Ψ, hs, hΨ, ⟨m, c, hc⟩, h⟩ := h
  obtain ⟨⟨aR, aL, τ, hτ⟩, h⟩ := h m c hc
  have e : ∀ x, Ψ x = lam T x := fun x => funext (hΨ x)
  obtain ⟨h2, h3⟩ := h aR aL τ hτ (x 0)
  have key : ∀ f : FiniteAreaSpace S → ℝ,
      DifferentiableAt ℝ (fun u => f (Ψ.symm u).forget) (Ψ (x 0)) →
        fderiv ℝ (fun u => f (Ψ.symm u).forget) (Ψ (x 0)) v = 0 := by
    intro f hf
    rw [e] at hf ⊢
    have e1 := hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
    have hc : ((fun u => f (Ψ.symm u).forget) ∘ fun s => lam T (x s)) = fun _ => f (x 0).forget :=
      funext fun s => by
        rw [Function.comp_apply, ← e, Ψ.left_inv (hs ▸ Set.mem_univ _), hx]
    rw [hc] at e1
    exact e1.unique (hasDerivAt_const _ _)
  rw [h3]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [key _ (h2 i).1, key _ (h2 i).2, zero_mul, mul_zero, sub_zero]

/-- The form is alternating. -/
theorem isDecoratedWeilPeterssonForm_swap (T : Surface.IdealTriangulation S F E)
    {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} (h : IsDecoratedWeilPeterssonForm T ω)
    (x : DecoratedSpace ι) (v w : E → ℝ) : ω x v w = -ω x w v := by
  obtain ⟨Ψ, -, -, ⟨m, c, hc⟩, h⟩ := h
  obtain ⟨⟨aR, aL, τ, hτ⟩, h⟩ := h m c hc
  rw [(h aR aL τ hτ x).2, (h aR aL τ hτ x).2, weilPeterssonPullback, weilPeterssonPullback,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Penner's formula**: the form is `-2` times the sum over the faces, with sides `a, b, c`
counterclockwise, of `d log λa ∧ d log λb + d log λb ∧ d log λc + d log λc ∧ d log λa`. -/
theorem isDecoratedWeilPeterssonForm_eq_sum [Fintype F] (hS : Surface.IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E)
    {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} (h : IsDecoratedWeilPeterssonForm T ω)
    (x : DecoratedSpace ι) (v w : E → ℝ) :
    ω x v w = -2 * ∑ f, ∑ k : Fin 3,
      dlogWedge (lam T x) v w (T.side f k) (T.side f (k + 1)) := by
  rw [h.unique (isDecoratedWeilPeterssonForm_triangleTwoForm hS hgn T)]
  simp only [triangleTwoForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  simp only [dlogWedge, lam]
  ring

/-- **The Kähler form of the Weil–Petersson metric**: a form is the one that is `∑ dℓᵢ ∧ dτᵢ` for
every pants decomposition if and only if it is `-1/2` times the pullback of the Weil–Petersson form
that comes from the Petersson product of quadratic differentials. -/
theorem isDecoratedWeilPeterssonForm_iff_kahler [Fintype F] (hS : Surface.IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E)
    {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι, X (lam T x) = x.forget) :
    IsDecoratedWeilPeterssonForm T ω ↔ ∀ x : DecoratedSpace ι,
      IsForm (positiveCharts T) X (lam T x) fun v w => -2 * ω x v w :=
  isDecoratedWeilPeterssonForm_iff_isForm hS hgn hX

/-- **The metric on quadratic differentials**: at every decorated point there are an orientation
preserving covering `p` of the metric and, for every vector `v`, its dual quadratic differential
`ψ v`, and the form is `-1/2` times the imaginary part of the Petersson product of the duals. -/
theorem isDecoratedWeilPeterssonForm_eq_coMetric [Fintype F]
    (hS : Surface.IsPuncturedSurface ι g n) (hgn : 2 < 2 * g + n)
    (T : Surface.IdealTriangulation S F E) {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ}
    (h : IsDecoratedWeilPeterssonForm T ω) {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι, X (lam T x) = x.forget) (x : DecoratedSpace ι) :
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (ψ : (E → ℝ) → QuadraticDifferential p),
      FiniteAreaSpace.mk p hp = x.forget ∧
      (∀ e ∈ positiveCharts T, ∀ z : ℍ, p z ∈ e.source →
        IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
      (∀ v, IsDual X (lam T x) v p (ψ v)) ∧
      ∀ v w, ω x v w = -(1 / 2) * (coMetric p (ψ w) (ψ v)).im := by
  obtain ⟨-, p, hp, ψ, h1, h2, h3, h4⟩ :=
    (isDecoratedWeilPeterssonForm_iff_kahler hS hgn T hX).1 h x
  exact ⟨p, hp, ψ, h1.trans (hX x), h2, h3, fun v w => by rw [← h4]; ring⟩

/-- **Wolpert's theorem**: the Kähler form of the Weil–Petersson metric, `-1/2` times the form that
comes from the Petersson product of quadratic differentials, is `∑ dℓᵢ ∧ dτᵢ` for every pants
decomposition `c` and all its twists `τ`, taken as lengths. -/
theorem kahler_eq_weilPeterssonPullback [Fintype F] (hS : Surface.IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E)
    {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι, X (lam T x) = x.forget)
    (hω : ∀ x : DecoratedSpace ι,
      IsForm (positiveCharts T) X (lam T x) fun v w => -2 * ω x v w)
    {m : ℕ} {c : Fin m → C(Circle, S)} (hc : IsPantsSystem c) {aR aL : Fin m → C(Circle, S)}
    {τ : Fin m → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) (x : DecoratedSpace ι)
    (v w : E → ℝ) :
    ω x v w = weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X (lam T x) v w := by
  obtain ⟨Ψ, hs, hΨ, -, h⟩ := (isDecoratedWeilPeterssonForm_iff_kahler hS hgn T hX).2 hω
  have e : ∀ x, Ψ x = lam T x := fun x => funext (hΨ x)
  rw [((h m c hc).2 aR aL τ hτ x).2, e]
  refine weilPeterssonPullback_congr c _ ?_ v w
  rw [← e]
  filter_upwards [Ψ.open_target.mem_nhds (Ψ.map_source (hs ▸ Set.mem_univ x))] with y hy
  rw [← hX, ← e, Ψ.right_inv hy]

/-- **One pants decomposition suffices**: a form is the Weil–Petersson form if and only if it is
`∑ dℓᵢ ∧ dτᵢ` for one pants decomposition and one choice of its twists, taken as lengths. -/
theorem isDecoratedWeilPeterssonForm_iff_weilPeterssonPullback [Fintype F]
    (hS : Surface.IsPuncturedSurface ι g n) (hgn : 2 < 2 * g + n)
    (T : Surface.IdealTriangulation S F E) {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ}
    {X : (E → ℝ) → FiniteAreaSpace S} (hX : ∀ x : DecoratedSpace ι, X (lam T x) = x.forget) {m : ℕ}
    {c : Fin m → C(Circle, S)} (hc : IsPantsSystem c) {aR aL : Fin m → C(Circle, S)}
    {τ : Fin m → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) :
    IsDecoratedWeilPeterssonForm T ω ↔ ∀ x v w,
      ω x v w = weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X (lam T x) v w := by
  have key {ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} (h : IsDecoratedWeilPeterssonForm T ω) :=
    kahler_eq_weilPeterssonPullback hS hgn T hX
      ((isDecoratedWeilPeterssonForm_iff_kahler hS hgn T hX).1 h) hc hτ
  have h0 := isDecoratedWeilPeterssonForm_triangleTwoForm (ι := ι) hS hgn T
  refine ⟨key, fun h => ?_⟩
  convert h0 using 1
  funext x v w
  rw [h, ← key h0]

/-- **The other orientation**: the triangulation with the same arcs whose faces list their sides
in the opposite order orients the surface the other way, and its form is the opposite one. -/
theorem isDecoratedWeilPeterssonForm_mirrored [Fintype F] (hS : Surface.IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E)
    {ω ω' : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ} (h : IsDecoratedWeilPeterssonForm T ω)
    (h' : IsDecoratedWeilPeterssonForm T.mirrored ω') (x : DecoratedSpace ι) (v w : E → ℝ) :
    ω' x v w = -ω x v w := by
  rw [isDecoratedWeilPeterssonForm_eq_sum hS hgn T h,
    isDecoratedWeilPeterssonForm_eq_sum hS hgn T.mirrored h', ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  simp only [Fin.sum_univ_three, Surface.IdealTriangulation.mirrored_side, dlogWedge, lam,
    Surface.IdealTriangulation.mirrored_edgeSet, show (-0 : Fin 3) = 0 from rfl,
    show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl,
    show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  ring

end General

/-! ### The once-punctured torus -/

section Torus

/-- **The value on the torus**: the form is `-4 / t ^ 2` on the first two unit vectors, where all
lambda lengths are `t`. -/
theorem isDecoratedWeilPeterssonForm_puncturedTorus :
    ∀ ω : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle) →
        (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ,
      IsDecoratedWeilPeterssonForm Surface.IdealTriangulation.puncturedTorus ω →
      ∀ x t, (∀ e, x.lambdaLength (Surface.IdealTriangulation.puncturedTorus.edgeSet e) = t) →
        ω x (Pi.single 0 1) (Pi.single 1 1) = -4 / t ^ 2 := by
  intro ω h x t hx
  rw [isDecoratedWeilPeterssonForm_unique _ h (isDecoratedWeilPeterssonForm_triangleTwoForm
    DecoratedTorus.isPuncturedSurface (by norm_num) _)]
  have hside : ∀ f k, Surface.IdealTriangulation.puncturedTorus.side f k =
      Surface.IdealTriangulation.torusSide f k := fun _ _ => rfl
  simp only [triangleTwoForm, dlogWedge, hx, hside, Fin.sum_univ_two]
  simp [Surface.IdealTriangulation.torusSide]
  ring

/-- **The example, nothing assumed**: on the punctured torus the form exists, and it is `-4` on the
first two unit vectors at some decorated point. -/
theorem exists_isDecoratedWeilPeterssonForm :
    ∃ (ω : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle) →
        (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
      (x : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle)),
      IsDecoratedWeilPeterssonForm Surface.IdealTriangulation.puncturedTorus ω ∧
      ω x (Pi.single 0 1) (Pi.single 1 1) = -4 := by
  obtain ⟨Ψ, -, -, hΨ, -, -, -, -, x, hx⟩ := DecoratedTorus.exists_chart
  have h := isDecoratedWeilPeterssonForm_triangleTwoForm DecoratedTorus.isPuncturedSurface
    (by norm_num) Surface.IdealTriangulation.puncturedTorus
  refine ⟨_, x, h, ?_⟩
  rw [isDecoratedWeilPeterssonForm_puncturedTorus _ h x 1 fun e => (hΨ x e).symm.trans (hx e)]
  norm_num

/-- **The form at every point of the torus, nothing assumed**: it exists, and on the first two unit
vectors it is `-4 / (a * b)` at every decorated point, `a` and `b` being its first two lambda
lengths. -/
theorem exists_isDecoratedWeilPeterssonForm_forall :
    ∃ ω : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle) →
        (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ,
      IsDecoratedWeilPeterssonForm Surface.IdealTriangulation.puncturedTorus ω ∧
      ∀ x, ω x (Pi.single 0 1) (Pi.single 1 1) =
        -4 / (x.lambdaLength (Surface.IdealTriangulation.puncturedTorus.edgeSet 0) *
          x.lambdaLength (Surface.IdealTriangulation.puncturedTorus.edgeSet 1)) := by
  refine ⟨_, isDecoratedWeilPeterssonForm_triangleTwoForm DecoratedTorus.isPuncturedSurface
    (by norm_num) _, fun x => ?_⟩
  have hside : ∀ f k, Surface.IdealTriangulation.puncturedTorus.side f k =
      Surface.IdealTriangulation.torusSide f k := fun _ _ => rfl
  simp only [triangleTwoForm, dlogWedge, hside, Fin.sum_univ_two]
  simp [Surface.IdealTriangulation.torusSide]
  ring

/-- **A non-example**: on the punctured torus the form is not zero. -/
theorem not_isDecoratedWeilPeterssonForm_zero :
    ¬ IsDecoratedWeilPeterssonForm Surface.IdealTriangulation.puncturedTorus fun
      (_ : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle)) _ _ => 0 := by
  intro h
  obtain ⟨Ψ, -, -, hΨ, -, -, -, -, x, hx⟩ := DecoratedTorus.exists_chart
  have e := isDecoratedWeilPeterssonForm_puncturedTorus _ h x 1 fun e => (hΨ x e).symm.trans (hx e)
  norm_num at e

end Torus

end FurtherTheory.DecoratedFormSanity

end

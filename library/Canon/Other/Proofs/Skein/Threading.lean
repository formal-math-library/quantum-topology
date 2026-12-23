import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Parallel copies and threading of a framed link

A band along a component of a framed link is an injectively immersed strip that leaves the component in the
direction of the framing; bands of different components are disjoint. Parallel copies of a
component are longitudes of its band, each framed along it. Threading a polynomial along the link
expands it in every component, the power `Xⁱ` standing for `i` parallel copies of the component.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `e : ℝ × ℝ → M` is a band of half-width `δ`: it is smooth, has period one in the first
variable and, on the closed strip where the second variable is at most `δ` in absolute value, it is
an immersion, injective modulo the period. In a Hausdorff manifold such a band is an embedding of
a compact annulus. -/
structure IsSmoothBand (I : ModelWithCorners ℝ E H) (e : ℝ × ℝ → M) (δ : ℝ) : Prop where
  width_pos : 0 < δ
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e
  periodic : ∀ s, Function.Periodic (fun t => e (t, s)) 1
  injective : ∀ t t' s s', |s| ≤ δ → |s'| ≤ δ → e (t, s) = e (t', s') →
    s = s' ∧ ∃ k : ℤ, t' = t + k
  immersion : ∀ t s, |s| ≤ δ → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s))

/-- The longitude at height `s` of a band, framed by the derivative across the band. -/
def bandLongitude (I : ModelWithCorners ℝ E H) (e : ℝ × ℝ → M) (s t : ℝ) : TangentBundle I M :=
  ⟨e (t, s), mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s) ((0, 1) : ℝ × ℝ)⟩

variable [IsManifold I ∞ M]

/-- Different longitudes of an embedded band form a framed link. -/
lemma IsSmoothBand.isFramedLinkBand {e : ℝ × ℝ → M} {δ : ℝ} (h : IsSmoothBand I e δ) {n : ℕ}
    {s : Fin n → ℝ} (hinj : Function.Injective s) (hs : ∀ j, |s j| < δ) :
    IsFramedLinkBand fun j t => bandLongitude I e (s j) t := by
  have hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      fun p : ℝ × ℝ => (⟨p, ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hp : ∀ r : ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, r) := fun r =>
    contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
  refine ⟨fun j => ((h.smooth.contMDiff_tangentMap (by simp)).comp hV).comp (hp _),
    fun j t => ?_, fun i j t t' heq => ?_, fun j t => ?_⟩
  · have key : e ∘ (fun p : ℝ × ℝ => p + (1, 0)) = e := funext fun p => by
      simpa [Prod.mk_add_mk, show p + ((1 : ℝ), (0 : ℝ)) = (p.1 + 1, p.2) from by ext <;> simp]
        using h.periodic p.2 p.1
    have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t + 1, s j) ((0, 1) : ℝ × ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s j) ((0, 1) : ℝ × ℝ) := by
      have htr : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p + (1, 0)) (t, s j)
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
        ((hasFDerivAt_id (t, s j)).add_const _).hasMFDerivAt
      have hc := ((h.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp (t, s j) htr
      rw [key] at hc
      rw [hc.mfderiv, show (t + 1, s j) = (t, s j) + ((1 : ℝ), (0 : ℝ)) from by ext <;> simp]
      rfl
    exact Bundle.TotalSpace.ext (h.periodic (s j) t) (heq_of_eq hd)
  · obtain ⟨hs', k, hk⟩ := h.injective t t' (s i) (s j) (hs i).le (hs j).le heq
    exact ⟨hinj hs', k, hk⟩
  · have hv : curveVelocity I (fun u => e (u, s j)) t =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s j) ((1, 0) : ℝ × ℝ) := by
      have hc := ((h.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp t
        (((hasFDerivAt_id t).prodMk (hasFDerivAt_const (s j) t)).hasMFDerivAt)
      rw [curveVelocity, show (fun u => e (u, s j)) = e ∘ fun u => (id u, s j) from rfl, hc.mfderiv]
      rfl
    show LinearIndependent ℝ (M := TangentSpace I (e (t, s j)))
      ![curveVelocity I (fun u => e (u, s j)) t,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s j) ((0, 1) : ℝ × ℝ)]
    rw [hv, LinearIndependent.pair_iff]
    intro a b hab
    let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s j)
    have hab' : a • D (1, 0) + b • D (0, 1) = 0 := hab
    rw [← D.map_smul, ← D.map_smul, ← D.map_add] at hab'
    have hab'' : D (a, b) = D 0 := by rw [D.map_zero]; simpa using hab'
    have h0 : ((a, b) : ℝ × ℝ) = 0 := h.immersion t (s j) (hs j).le hab''
    simpa using h0

/-- The framed link formed by different longitudes of an embedded band. -/
def IsSmoothBand.longitudes {e : ℝ × ℝ → M} {δ : ℝ} (h : IsSmoothBand I e δ) {n : ℕ}
    (s : Fin n → ℝ) (hinj : Function.Injective s) (hs : ∀ j, |s j| < δ) : FramedLink I M where
  numComponents := n
  band j t := bandLongitude I e (s j) t
  isFramedLinkBand := h.isFramedLinkBand hinj hs

namespace FramedLink

/-- `L` is the union of `i c` parallel copies of each component `c` of the framed link `K`, taken
in the direction of the framing: pairwise disjoint embedded bands have the components of `K` as
their central longitudes, the framing pointing across the bands, and the components of `L` are
`i c` different longitudes of the band of each `c`, framed likewise.


-/
def IsParallelCopies (K : FramedLink I M) (i : Fin K.numComponents → ℕ) (L : FramedLink I M) :
    Prop :=
  ∃ (e : Fin K.numComponents → ℝ × ℝ → M) (δ : ℝ),
    (∀ c, IsSmoothBand I (e c) δ) ∧
    (∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c') ∧
    (∀ c t, K.band c t = bandLongitude I (e c) 0 t) ∧
    ∃ (f : Fin L.numComponents ≃ (c : Fin K.numComponents) × Fin (i c))
      (s : Fin L.numComponents → ℝ),
      (∀ j j', (f j).1 = (f j').1 → s j = s j' → j = j') ∧ (∀ j, |s j| < δ) ∧
      ∀ j t, L.band j t = bandLongitude I (e (f j).1) (s j) t

end FramedLink

namespace SkeinModule

variable [FiniteDimensional ℝ E] {R : Type*} [CommRing R]

/-- The skein `x` is obtained by threading the polynomial `P = ∑ aᵢ Xⁱ` along the framed link `K`:
it is the sum, over all choices of an exponent `i c` for each component `c`, of the product of the
coefficients `a_(i c)` times the class of the union of `i c` parallel copies of each component.


-/
def IsThreading (o : ManifoldOrientation I M) (A : Rˣ) (P : Polynomial R) (K : FramedLink I M)
    (x : SkeinModule o R A) : Prop :=
  ∃ L : (Fin K.numComponents → ℕ) → FramedLink I M, (∀ i, K.IsParallelCopies i (L i)) ∧
    x = ∑ i ∈ Fintype.piFinset fun _ => P.support,
      (∏ c, P.coeff (i c)) • SkeinModule.mk o R A (L i)

end SkeinModule

end Canon

end

/-
Tests for Chebyshev-Frobenius maps between skein modules.
-/
import Canon.Skein.ChebyshevFrobeniusB
import Canon.Skein.Threading.Sanity
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.CircleBand
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.StackLinking
import Canon.Lemmas.Skein.StackUnion
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Tests for `Skein.IsChebyshevFrobenius`

Examples: the identity of a skein module is a Chebyshev-Frobenius map of degree one, and it is
the only one; over a ring in which `2 = 0` the coefficient of the empty link gives a
Chebyshev-Frobenius map of degree zero.

Properties: a Chebyshev-Frobenius map of a given degree between two skein modules is unique; it
fixes the class of the empty link; the polynomial it threads is the one given by the recurrence
`T_0 = 2`, `T_1 = X`, `T_(n+2) = X * T_(n+1) - T_n`.

Values: on a framed knot `K` a Chebyshev-Frobenius map of degree `0` takes the value `2 [∅]`, of
degree `2` the value `[K²] - 2 [∅]` and of degree `3` the value `[K³] - 3 [K]`, where `Kʲ` is
`j` parallel copies of `K`; in every degree `N` the value is the difference of the threadings of
the Chebyshev polynomials of the second kind `S_N` and `S_(N-2)`; for the cylinder
`S¹ × [-1, 1]` in `ℂ × ℝ` the two parallel copies are the cylinders `S¹ × [-1, -1/3]` and
`S¹ × [1/3, 1]`; on the class of a simple closed curve `C` of a surface, framed vertically, the
value is `T_N([C])`, computed in the skein algebra of the surface, and the values of maps of
degrees `k`, `l`, `k + l` and `k - l` satisfy the product rule `T_k T_l = T_(k+l) + T_(k-l)`.

Thickened surfaces: a Chebyshev-Frobenius map between the skein algebras of a surface is a
homomorphism of algebras, since the value on a framed link stacked above another is the product
of the two values.  On the torus it sends the curve of coprime slope `(p, q)` to the threaded
element `(N p, N q)_T` of Frohman and Gelca.  For two curves meeting once the values on them
and on the two curves resolving the crossing satisfy the skein relation at `ζ ^ (N ^ 2)`, which
forces a linear relation between two threaded elements with coefficients `ζ ^ (N ^ 2) - ε` and
`ζ⁻¹ ^ (N ^ 2) - ε⁻¹`: the sources take `ε = ζ ^ (N ^ 2)`.  The value on a curve commutes with
every threaded element when `ζ ^ (2 N) = 1`, and anticommutes with a curve meeting it once when
`ζ ^ (2 N) = -1`.

Links with several components: on a link with `n` components a map of
degree `0` takes the value `2 ^ n [∅]`, and for `ζ ^ 4 = -1` the coefficient of the empty link
in the value of a map of degree `N` is `T_N(0) ^ n`; for `ζ ^ 3 = -1` its augmentation is
`(ζ ^ N + ζ⁻¹ ^ N) ^ n`, by the identity `T_N (x + x⁻¹) = x ^ N + x⁻¹ ^ N`.

Independence of the parametrisation: in a Hausdorff manifold it is enough to check the
condition for one family of bands of every framed link, since the threading of one polynomial
along all components does not depend on the family of bands sweeping out the link.

Non-examples: for `ζ ^ 4 = -1` the zero map is not a Chebyshev-Frobenius map of any degree, the
identity is not one of degree two as soon as there is a nonempty framed link, as in `ℂ × ℝ`, and
on a manifold with a framed knot a map of degree one is not also one of degree zero.

The trivial framed knot: in the thickened plane a Chebyshev-Frobenius map of degree `N` sends
the class of the round cylinder over the unit circle to `((-ζ²) ^ N + (-ζ⁻²) ^ N) [∅]`, the
value of `T_N` at `-ζ² - ζ⁻²`, so that `-(ε² + ε⁻²) [∅] = ((-ζ²) ^ N + (-ζ⁻²) ^ N) [∅]` in the
skein module at `ζ`.  For `ζ ^ 4 = -1` or `ζ ^ 3 = -1` this is an identity between the two
parameters in the ring; in degree two with `ζ ^ 4 = -1` it forces `ε² = 1` over a reduced ring,
and there is no Chebyshev-Frobenius map of degree two when `ε ^ 4 = -1` also and `2 ≠ 0`.

A framed knot whose framing is not vertical: in the thickened plane, at a primitive twelfth root
of unity `ζ`, a Chebyshev-Frobenius map of degree three does not send the class of the framed
knot `K` swept out by the band with one full twist to `T_3 ([K])`, because three parallel copies
of the band are linked with one another and their class is not the cube of the class of `K`.
-/

namespace Skein.ChebyshevFrobeniusSanity

open Set Polynomial
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] {o : Manifold.Orientation I M} {ε ζ : Rˣ}

/-! ### Example, uniqueness, the empty link -/

/-- The identity of a skein module is a Chebyshev-Frobenius map of degree one: threading
`T_1 = X` along a framed link gives back its class. -/
theorem isChebyshevFrobenius_one_id [T2Space M] :
    IsChebyshevFrobenius 1 (LinearMap.id : SkeinModule o R ζ →ₗ[R] SkeinModule o R ζ) := by
  intro n b L hb hL
  rw [LinearMap.id_apply, Nat.cast_one, Chebyshev.C_one, thread, thread_X o ζ hb L hL]

/-- Two Chebyshev-Frobenius maps of the same degree between the same skein modules are equal. -/
theorem eq_of_isChebyshevFrobenius [T2Space M] {N : ℕ}
    {f g : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius N f) (hg : IsChebyshevFrobenius N g) : f = g := by
  refine SkeinModule.hom_ext o R ε fun L => ?_
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  rw [hf n b L hb hL, hg n b L hb hL]

/-- A Chebyshev-Frobenius map of degree one from a skein module to itself is the identity. -/
theorem eq_id_of_isChebyshevFrobenius_one [T2Space M]
    {f : SkeinModule o R ζ →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius 1 f) : f = LinearMap.id :=
  eq_of_isChebyshevFrobenius hf isChebyshevFrobenius_one_id

/-- A Chebyshev-Frobenius map sends the class of the empty link to the class of the empty
link. -/
theorem map_mk_empty [T2Space M] {N : ℕ} {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius N f) : f (SkeinModule.mk o R ε ∅) = SkeinModule.mk o R ζ ∅ := by
  have hb : IsBandFamily I (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → M)) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hL : ((∅ : FramedLink I M) : Set M) = bandSet fun i : Fin 0 => (i.elim0 : ℝ × ℝ → M) := by
    ext x
    simp only [FramedLink.coe_empty, mem_empty_iff_false, bandSet, mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0
  rw [hf 0 _ ∅ hb hL, thread, thread_fin_zero]

/-- Over a ring in which `2 = 0`, so that `T_0 = 2` is the zero polynomial, and for `ε ^ 4 = -1`,
the map sending a skein to its coefficient of the empty link times the class of the empty link
is a Chebyshev-Frobenius map of degree zero: it kills the class of every nonempty framed link,
as threading the zero polynomial does. -/
theorem isChebyshevFrobenius_zero_of_two_eq_zero [T2Space M] (h2 : (2 : R) = 0)
    (hε : (ε : R) ^ 4 = -1) :
    IsChebyshevFrobenius 0 ((LinearMap.toSpanSingleton R (SkeinModule o R ζ)
      (SkeinModule.mk o R ζ ∅)).comp (SkeinModule.emptyIndicator o R ε hε)) := by
  intro n b L hb hL
  have h := thread_C o ζ (fun _ : Fin n => (2 : R)) b
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hT : (fun _ : Fin n => Chebyshev.C R ((0 : ℕ) : ℤ)) = fun _ => Polynomial.C (2 : R) := by
    funext i
    rw [Nat.cast_zero, Chebyshev.C_zero, map_ofNat]
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, SkeinModule.emptyIndicator_mk, thread,
    hT, h]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos (hL.trans ((bandSet_eq_empty_iff b).2 rfl)), pow_zero]
  · have hne : (L : Set M) ≠ ∅ := by
      rw [hL]
      exact fun h0 => hn ((bandSet_eq_empty_iff b).1 h0)
    rw [if_neg hne, h2, zero_pow hn]

/-! ### The polynomial that is threaded -/

/-- The polynomial threaded by a Chebyshev-Frobenius map of degree `N` is the `N`-th member of
the sequence given by `T 0 = 2`, `T 1 = X` and `T (n + 2) = X * T (n + 1) - T n`. -/
theorem isChebyshevFrobenius_iff_of_recurrence [T2Space M] (T : ℕ → R[X]) (h0 : T 0 = 2)
    (h1 : T 1 = X)
    (h : ∀ n, T (n + 2) = X * T (n + 1) - T n) (N : ℕ)
    (f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ) :
    IsChebyshevFrobenius N f ↔ ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (L : FramedLink I M),
      IsBandFamily I b → (L : Set M) = bandSet b →
        f (SkeinModule.mk o R ε L) = thread o ζ (T N) b := by
  have hT : ∀ n : ℕ, T n = Chebyshev.C R n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rw [h0, Nat.cast_zero, Chebyshev.C_zero]
    | one => rw [h1, Nat.cast_one, Chebyshev.C_one]
    | more n ih1 ih2 =>
      have h2 := Chebyshev.C_add_two R (n : ℤ)
      push_cast at ih2 ⊢
      rw [h n, ih1, ih2, h2]
  rw [hT N]
  rfl

/-! ### Values on framed knots -/

/-- The value of a Chebyshev-Frobenius map of degree `N` on a framed knot `K` with band `β`: the
coefficient of `X ^ j` in `T_N` multiplies the class of `j` parallel copies of `K`. -/
theorem map_mk_knot [T2Space M] {N : ℕ} {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius N f) {β : ℝ × ℝ → M} (hβ : IsBandFamily I fun _ : Fin 1 => β)
    (K : FramedLink I M) (hK : (K : Set M) = bandSet fun _ : Fin 1 => β) :
    f (SkeinModule.mk o R ε K) = (Chebyshev.C R N).sum fun j a =>
      a • SkeinModule.mk o R ζ (cable I (fun _ : Fin 1 => β) fun _ => j) := by
  rw [hf 1 _ K hβ hK, thread, thread_knot]

/-- A Chebyshev-Frobenius map of degree two sends the class of a framed knot `K` to
`[K²] - 2 [∅]`, where `K²` is two parallel copies of `K`: `T_2 = X² - 2`. -/
theorem map_mk_knot_two [T2Space M] {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius 2 f) {β : ℝ × ℝ → M} (hβ : IsBandFamily I fun _ : Fin 1 => β)
    (K : FramedLink I M) (hK : (K : Set M) = bandSet fun _ : Fin 1 => β) :
    f (SkeinModule.mk o R ε K) =
      SkeinModule.mk o R ζ (cable I (fun _ : Fin 1 => β) fun _ => 2) -
        (2 : R) • SkeinModule.mk o R ζ ∅ := by
  have h2 : Chebyshev.C R ((2 : ℕ) : ℤ) = X ^ 2 - Polynomial.C 2 := by
    rw [Nat.cast_ofNat, Chebyshev.C_two]
    rfl
  rw [hf 1 _ K hβ hK, thread, h2, thread_knot_sub, thread_knot_X_pow, thread_knot_C]

/-- A Chebyshev-Frobenius map of degree three sends the class of a framed knot `K` to
`[K³] - 3 [K]`, where `K³` is three parallel copies of `K`: `T_3 = X³ - 3 X`. -/
theorem map_mk_knot_three [T2Space M] {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius 3 f) {β : ℝ × ℝ → M} (hβ : IsBandFamily I fun _ : Fin 1 => β)
    (K : FramedLink I M) (hK : (K : Set M) = bandSet fun _ : Fin 1 => β) :
    f (SkeinModule.mk o R ε K) =
      SkeinModule.mk o R ζ (cable I (fun _ : Fin 1 => β) fun _ => 3) -
        (3 : R) • SkeinModule.mk o R ζ K := by
  have h3 : Chebyshev.C R ((3 : ℕ) : ℤ) = X ^ 3 - (3 : R) • X ^ 1 := by
    have h := Chebyshev.C_add_two R 1
    rw [show (1 : ℤ) + 2 = ((3 : ℕ) : ℤ) by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      Chebyshev.C_two, Chebyshev.C_one] at h
    rw [h, smul_eq_C_mul]
    simp only [map_ofNat]
    ring
  rw [hf 1 _ K hβ hK, thread, h3, thread_knot_sub, thread_knot_smul, thread_knot_X_pow, thread_knot_X_pow,
    cable_one hβ K hK]

/-- The identity `T_N = S_N - S_(N-2)` between the Chebyshev polynomials of the two kinds, read
on a framed knot `K`: the value of a Chebyshev-Frobenius map of degree `N` on the class of `K`
is the difference of the elements obtained by threading `S_N` and `S_(N-2)` along `K`.  Here
`S_0 = 1`, `S_1 = X` and `S_(n+1) = X * S_n - S_(n-1)`, continued to `S_(-1) = 0` and
`S_(-2) = -1`; this is Mathlib's `Polynomial.Chebyshev.S`. -/
theorem map_mk_knot_eq_thread_S_sub [T2Space M] {N : ℕ}
    {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius N f) {β : ℝ × ℝ → M} (hβ : IsBandFamily I fun _ : Fin 1 => β)
    (K : FramedLink I M) (hK : (K : Set M) = bandSet fun _ : Fin 1 => β) :
    f (SkeinModule.mk o R ε K) =
      threadFamily o ζ (fun _ : Fin 1 => Chebyshev.S R N) (fun _ => β) -
        threadFamily o ζ (fun _ : Fin 1 => Chebyshev.S R (N - 2)) (fun _ => β) := by
  rw [hf 1 _ K hβ hK, thread, Chebyshev.C_eq_S_sub_S, thread_knot_sub]

/-- In `ℂ × ℝ`, a Chebyshev-Frobenius map of degree two sends the class of the cylinder
`S¹ × [-1, 1]` to the class of the two cylinders `S¹ × [-1, -1/3]` and `S¹ × [1/3, 1]` minus
twice the class of the empty link. -/
theorem map_mk_cylinder_two {o : Manifold.Orientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)}
    {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ} (hf : IsChebyshevFrobenius 2 f)
    (K K₂ : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ))
    (hK : (K : Set (ℂ × ℝ)) = {x | ‖x.1‖ = 1 ∧ |x.2| ≤ 1})
    (hK₂ : (K₂ : Set (ℂ × ℝ)) = {x | ‖x.1‖ = 1 ∧ x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∪ Icc (1 / 3) 1}) :
    f (SkeinModule.mk o R ε K) = SkeinModule.mk o R ζ K₂ - (2 : R) • SkeinModule.mk o R ζ ∅ := by
  have h := map_mk_knot_two hf CircleBand.isBandFamily_band K
    (hK.trans CircleBand.bandSet_band.symm)
  have hc : cable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => CircleBand.band) (fun _ => 2) = K₂ := by
    refine FramedLink.ext ?_
    rw [coe_cable CircleBand.isBandFamily_band, hK₂, parallelStrip_two,
      ← CircleBand.image_band_prod]
    ext x
    constructor
    · rintro ⟨-, s, t, ht, rfl⟩
      exact ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨0, s, t, ht, rfl⟩
  rw [h, hc]

/-- On the class of a simple closed curve of a surface, framed vertically, a Chebyshev-Frobenius
map of degree `N` between the skein algebras of the surface takes the value of the polynomial
`T_N` at the class of the same curve: threading along such a curve is evaluating in the skein
algebra.  The curve is given by a smooth immersion `γ` of period `1` that is injective up to its
period. -/
theorem map_curveClass {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F] [T2Space F]
    {o : Manifold.Orientation J F} {N : ℕ}
    {f : SkeinModule (thickenedOrientation o) R ε →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    (hf : IsChebyshevFrobenius N f) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) J γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, J.IsInteriorPoint (γ t)) :
    f (curveClass o R ε (range γ)) = aeval (curveClass o R ζ (range γ)) (Chebyshev.C R N) := by
  obtain ⟨hb, hK⟩ := isBandFamily_verticalBand_standard hγ hγp himm hinj hint
  rw [curveClass_of_forall_isInteriorPoint o R ε (by rintro _ ⟨t, rfl⟩; exact hint t)]
  exact (hf 1 _ _ hb hK).trans (threadSum_mk_cable_verticalBand o R ζ hγ hγp himm hinj hint _)

/-- For the unit circle of the plane `ℂ`: a Chebyshev-Frobenius map of degree `N` between the
skein algebras of the plane sends the class of the unit circle to `T_N` of its class. -/
theorem map_curveClass_unitCircle {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {N : ℕ}
    {f : SkeinModule (thickenedOrientation o) R ε →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    (hf : IsChebyshevFrobenius N f) :
    f (curveClass o R ε {z : ℂ | ‖z‖ = 1}) =
      aeval (curveClass o R ζ {z : ℂ | ‖z‖ = 1}) (Chebyshev.C R N) := by
  rw [← CircleBand.range_curve]
  exact map_curveClass hf (contMDiff_iff_contDiff.2 CircleBand.contDiff_curve)
    CircleBand.periodic_curve CircleBand.mfderiv_curve_ne_zero
    (fun _ _ h => CircleBand.curve_eq_imp h) fun _ => BoundarylessManifold.isInteriorPoint

/-- The product rule `T_k T_l = T_(k+l) + T_(k-l)`, `l ≤ k`, of the Chebyshev polynomials, read
on Chebyshev-Frobenius maps: on the class of a simple closed curve of a surface, framed
vertically, the product in the skein algebra of the values of maps of degrees `k` and `l` is the
sum of the values of maps of degrees `k + l` and `k - l`.  The four maps go to the same skein
algebra, from the skein algebras at any four parameters. -/
theorem map_curveClass_mul {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F] [T2Space F]
    {o : Manifold.Orientation J F} {ε₁ ε₂ ε₃ ε₄ : Rˣ} {k l : ℕ} (hlk : l ≤ k)
    {f₁ : SkeinModule (thickenedOrientation o) R ε₁ →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    {f₂ : SkeinModule (thickenedOrientation o) R ε₂ →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    {f₃ : SkeinModule (thickenedOrientation o) R ε₃ →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    {f₄ : SkeinModule (thickenedOrientation o) R ε₄ →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    (h₁ : IsChebyshevFrobenius k f₁) (h₂ : IsChebyshevFrobenius l f₂)
    (h₃ : IsChebyshevFrobenius (k + l) f₃) (h₄ : IsChebyshevFrobenius (k - l) f₄)
    {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) J γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, J.IsInteriorPoint (γ t)) :
    f₁ (curveClass o R ε₁ (range γ)) * f₂ (curveClass o R ε₂ (range γ)) =
      f₃ (curveClass o R ε₃ (range γ)) + f₄ (curveClass o R ε₄ (range γ)) := by
  rw [map_curveClass h₁ hγ hγp himm hinj hint, map_curveClass h₂ hγ hγp himm hinj hint,
    map_curveClass h₃ hγ hγp himm hinj hint, map_curveClass h₄ hγ hγp himm hinj hint,
    ← map_mul, ← map_add, Chebyshev.C_mul_C, Nat.cast_add, Nat.cast_sub hlk]

/-! ### Thickened surfaces: an algebra homomorphism -/

section Surface

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {N : ℕ}
  {f : SkeinModule (thickenedOrientation oF) R ε →ₗ[R] SkeinModule (thickenedOrientation oF) R ζ}

/-- **A Chebyshev-Frobenius map between the skein algebras of a surface respects the products.**
The product is stacking, the parallel copies of a stack are the stacks of the parallel copies,
and so threading along a stack is the product of the threadings. -/
theorem map_mul_of_isChebyshevFrobenius [T2Space F] (hf : IsChebyshevFrobenius N f)
    (x y : SkeinModule (thickenedOrientation oF) R ε) : f (x * y) = f x * f y :=
  map_mul_of_map_mk_eq_thread _ f hf x y

/-- A Chebyshev-Frobenius map between the skein algebras of a surface preserves the unit, the
class of the empty link. -/
theorem map_one_of_isChebyshevFrobenius [T2Space F] (hf : IsChebyshevFrobenius N f) : f 1 = 1 :=
  map_one_of_map_mk_eq_thread _ f hf

/-- A Chebyshev-Frobenius map between the skein algebras of a surface is a homomorphism of
algebras. -/
theorem exists_algHom_of_isChebyshevFrobenius [T2Space F] (hf : IsChebyshevFrobenius N f) :
    ∃ g : SkeinModule (thickenedOrientation oF) R ε →ₐ[R]
        SkeinModule (thickenedOrientation oF) R ζ, ∀ x, g x = f x :=
  ⟨AlgHom.ofLinearMap f (map_one_of_isChebyshevFrobenius hf)
    (map_mul_of_isChebyshevFrobenius hf), fun _ => rfl⟩

/-- The value on a framed link stacked above another is the product of the two values. -/
theorem map_mk_stack [T2Space F] (hf : IsChebyshevFrobenius N f)
    (L₁ L₂ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    f (SkeinModule.mk (thickenedOrientation oF) R ε (L₁.stack L₂)) =
      f (SkeinModule.mk (thickenedOrientation oF) R ε L₁) *
        f (SkeinModule.mk (thickenedOrientation oF) R ε L₂) := by
  rw [← SkeinAlgebra.mk_mul_mk, map_mul_of_isChebyshevFrobenius hf]

end Surface

/-! ### The torus -/

section Torus

variable {N : ℕ}
  {f : SkeinModule (thickenedOrientation Surface.torusOrientation) R ε →ₗ[R]
    SkeinModule (thickenedOrientation Surface.torusOrientation) R ζ}

/-- On the torus a Chebyshev-Frobenius map of degree `N` sends the class of the curve of coprime
slope `(p, q)` to the threaded element `(N p, N q)_T` of Frohman and Gelca. -/
theorem map_curveClass_torusCurve (hf : IsChebyshevFrobenius N f) {p q : ℤ}
    (h : IsCoprime p q) :
    f (curveClass Surface.torusOrientation R ε (torusCurve p q)) =
      torusThreaded R ζ (N * p, N * q) := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  have key := map_curveClass hf (Torus.contMDiff_slopeParam p q) (Torus.periodic_slopeParam p q)
    (fun t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun t => BoundarylessManifold.isInteriorPoint)
  rw [range_slopeParam_eq_torusCurve] at key
  rw [key]
  have h2 := torusThreaded_zsmul R ζ (u := (p, q)) h N
  simpa using h2.symm

/-- **The skein relation at `ζ ^ (N ^ 2)` among the values.**  Let `p s - q r = 1`, so that the
curves of slopes `(p, q)` and `(r, s)` of the torus meet once.  The values of a
Chebyshev-Frobenius map of degree `N` on these two curves and on the curves of slopes
`(p + r, q + s)` and `(p - r, q - s)`, into which the crossing is resolved, satisfy the skein
relation with `ζ ^ (N ^ 2)` in the place of the parameter, whatever `ε` is. -/
theorem map_torusCurve_mul_map_torusCurve (hf : IsChebyshevFrobenius N f) {p q r s : ℤ}
    (h : p * s - q * r = 1) :
    f (curveClass Surface.torusOrientation R ε (torusCurve p q)) *
        f (curveClass Surface.torusOrientation R ε (torusCurve r s)) =
      (ζ : R) ^ N ^ 2 • f (curveClass Surface.torusOrientation R ε (torusCurve (p + r) (q + s))) +
        ((ζ⁻¹ : Rˣ) : R) ^ N ^ 2 •
          f (curveClass Surface.torusOrientation R ε (torusCurve (p - r) (q - s))) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linarith⟩
  have h3 : IsCoprime (p + r) (q + s) := ⟨-q, p, by linear_combination h⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨q, -p, by linear_combination h⟩
  have e1 : (N : ℤ) * p * (N * s) - N * q * (N * r) = ((N ^ 2 : ℕ) : ℤ) := by
    push_cast
    linear_combination (N : ℤ) ^ 2 * h
  rw [map_curveClass_torusCurve hf h1, map_curveClass_torusCurve hf h2,
    map_curveClass_torusCurve hf h3, map_curveClass_torusCurve hf h4,
    ThreadingSanity.torusThreaded_mul, e1, ← mul_add, ← mul_add, ← mul_sub, ← mul_sub,
    zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

/-- **Why the sources take `ε = ζ ^ (N ^ 2)`.**  Let `p s - q r = 1`, so that the curves of
slopes `(p, q)` and `(r, s)` of the torus meet once and their product at the parameter `ε` is
`ε [p + r, q + s] + ε⁻¹ [p - r, q - s]`.  A Chebyshev-Frobenius map of degree `N` is
multiplicative, and its values satisfy the skein relation at `ζ ^ (N ^ 2)`, so its values on the
curves of slopes `(p + r, q + s)` and `(p - r, q - s)`, the threaded elements
`(N (p + r), N (q + s))_T` and `(N (p - r), N (q - s))_T`, satisfy a linear relation with
coefficients `ζ ^ (N ^ 2) - ε` and `ζ⁻¹ ^ (N ^ 2) - ε⁻¹`. -/
theorem smul_torusThreaded_add_eq_zero (hf : IsChebyshevFrobenius N f) {p q r s : ℤ}
    (h : p * s - q * r = 1) :
    ((ζ : R) ^ N ^ 2 - (ε : R)) • torusThreaded R ζ (N * (p + r), N * (q + s)) +
      (((ζ⁻¹ : Rˣ) : R) ^ N ^ 2 - ((ε⁻¹ : Rˣ) : R)) •
        torusThreaded R ζ (N * (p - r), N * (q - s)) = 0 := by
  have h3 : IsCoprime (p + r) (q + s) := ⟨-q, p, by linear_combination h⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨q, -p, by linear_combination h⟩
  have himg := congrArg f (curveClass_torusCurve_mul_of_det_eq_one R ε h)
  rw [map_mul_of_isChebyshevFrobenius hf, map_torusCurve_mul_map_torusCurve hf h, map_add,
    map_smul, map_smul, map_curveClass_torusCurve hf h3, map_curveClass_torusCurve hf h4]
    at himg
  rw [sub_smul, sub_smul, ← sub_eq_zero.mpr himg]
  abel

/-- **Transparency on the torus.**  If `ζ ^ (2 N) = 1`, the value of a Chebyshev-Frobenius map
of degree `N` on the curve of a coprime slope commutes with every threaded element `(r, s)_T`
of the skein algebra of the torus at `ζ`. -/
theorem commute_map_torusCurve_torusThreaded (hf : IsChebyshevFrobenius N f) {p q : ℤ}
    (h : IsCoprime p q) (hζ : (ζ : R) ^ (2 * N) = 1) (r s : ℤ) :
    Commute (f (curveClass Surface.torusOrientation R ε (torusCurve p q)))
      (torusThreaded R ζ (r, s)) := by
  rw [map_curveClass_torusCurve hf h, ← ThreadingSanity.thread_chebyshev_torus ζ h N]
  exact ThreadingSanity.thread_chebyshev_torus_commute_torusThreaded ζ h hζ r s

/-- **Skew-transparency on the torus.**  If `ζ ^ (2 N) = -1` and `p s - q r = 1`, the value of a
Chebyshev-Frobenius map of degree `N` on the curve of slope `(p, q)` anticommutes with the class
of the curve of slope `(r, s)`, which meets that curve once. -/
theorem map_torusCurve_mul_curveClass_eq_neg (hf : IsChebyshevFrobenius N f) {p q r s : ℤ}
    (h : p * s - q * r = 1) (hζ : (ζ : R) ^ (2 * N) = -1) :
    f (curveClass Surface.torusOrientation R ε (torusCurve p q)) *
        curveClass Surface.torusOrientation R ζ (torusCurve r s) =
      -(curveClass Surface.torusOrientation R ζ (torusCurve r s) *
        f (curveClass Surface.torusOrientation R ε (torusCurve p q))) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  rw [map_curveClass_torusCurve hf h1, ← ThreadingSanity.thread_chebyshev_torus ζ h1 N]
  exact ThreadingSanity.thread_chebyshev_torus_anticommute ζ h hζ

end Torus

/-! ### Values on framed links with several components -/

/-- A Chebyshev-Frobenius map of degree zero sends the class of a framed link with `n`
components to `2 ^ n` times the class of the empty link: `T_0 = 2`. -/
theorem map_mk_of_degree_zero [T2Space M] {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius 0 f) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (L : FramedLink I M) (hL : (L : Set M) = bandSet b) :
    f (SkeinModule.mk o R ε L) = (2 : R) ^ n • SkeinModule.mk o R ζ ∅ := by
  have h := thread_C o ζ (fun _ : Fin n => (2 : R)) b
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [hf n b L hb hL, thread, ← h, Nat.cast_zero, Chebyshev.C_zero]
  simp only [map_ofNat]

/-- For `ζ ^ 4 = -1`, the coefficient of the empty link in the value of a Chebyshev-Frobenius map
of degree `N` on a framed link with `n` components is the `n`-th power of the constant term of
`T_N`. -/
theorem emptyIndicator_map_mk [T2Space M] (hζ : (ζ : R) ^ 4 = -1) {N : ℕ}
    {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ} (hf : IsChebyshevFrobenius N f) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b) :
    SkeinModule.emptyIndicator o R ζ hζ (f (SkeinModule.mk o R ε L)) =
      (Chebyshev.C R N).coeff 0 ^ n := by
  rw [hf n b L hb hL, thread, emptyIndicator_thread o ζ hζ hb, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- For `ζ ^ 4 = -1`, the coefficient of the empty link in the value of a Chebyshev-Frobenius map
of degree two on a framed link with `n` components is `(-2) ^ n`. -/
theorem emptyIndicator_map_mk_two [T2Space M] (hζ : (ζ : R) ^ 4 = -1)
    {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ} (hf : IsChebyshevFrobenius 2 f) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b) :
    SkeinModule.emptyIndicator o R ζ hζ (f (SkeinModule.mk o R ε L)) = (-2 : R) ^ n := by
  rw [emptyIndicator_map_mk hζ hf hb L hL, Nat.cast_ofNat, Chebyshev.C_two]
  simp [coeff_X_pow]

/-- For `ζ ^ 3 = -1` the skein module of a Hausdorff manifold has the augmentation sending the
class of a link with `k` components to `(ζ + ζ⁻¹) ^ k`.  On the value of a Chebyshev-Frobenius
map of degree `N` at a framed link with `n` components it takes the value `(ζ ^ N + ζ⁻¹ ^ N) ^ n`:
this is the identity `T_N (x + x⁻¹) = x ^ N + x⁻¹ ^ N`, which characterises `T_N`. -/
theorem augmentation_map_mk [T2Space M] (hζ : (ζ : R) ^ 3 = -1) {N : ℕ}
    {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ} (hf : IsChebyshevFrobenius N f) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b) :
    SkeinModule.augmentation o R ζ hζ (f (SkeinModule.mk o R ε L)) =
      ((ζ : R) ^ N + ((ζ⁻¹ : Rˣ) : R) ^ N) ^ n := by
  rw [hf n b L hb hL]
  exact ThreadingSanity.augmentation_thread_chebyshev o ζ hζ hb N

/-! ### The parametrisation of the bands does not matter -/

/-- In a Hausdorff manifold the condition on a Chebyshev-Frobenius map does not depend on the
way in which the bands of the framed links are parametrised: it is enough that for every framed
link `L` the value at `[L]` is the threading of `T_N` along one family of bands sweeping out
`L`.  Indeed two such families have isotopic cables, so the threadings along them agree. -/
theorem isChebyshevFrobenius_iff_exists [T2Space M] {N : ℕ}
    {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ} :
    IsChebyshevFrobenius N f ↔ ∀ L : FramedLink I M, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M),
      IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
        f (SkeinModule.mk o R ε L) = thread o ζ (Chebyshev.C R N) b := by
  constructor
  · intro hf L
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    exact ⟨n, b, hb, hL, hf n b L hb hL⟩
  · intro h n b L hb hL
    obtain ⟨n', b', hb', hL', hf⟩ := h L
    rw [hf]
    exact thread_const_eq_of_bandSet_eq o ζ hb hb' (hL.symm.trans hL') _

/-! ### Non-examples -/

/-- For `ζ ^ 4 = -1` over a nontrivial ring, the zero map is not a Chebyshev-Frobenius map, of
any degree: it does not fix the class of the empty link. -/
theorem not_isChebyshevFrobenius_zero [T2Space M] [Nontrivial R] (hζ : (ζ : R) ^ 4 = -1) (N : ℕ) :
    ¬ IsChebyshevFrobenius N (0 : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ) := by
  intro h
  have h0 := map_mk_empty h
  rw [LinearMap.zero_apply] at h0
  exact SkeinModule.mk_empty_ne_zero o R ζ hζ h0.symm

/-- For `ζ ^ 4 = -1` over a reduced ring in which `2 ≠ 0`, the identity of the skein module of a
manifold with a nonempty framed link is not a Chebyshev-Frobenius map of degree two. -/
theorem not_isChebyshevFrobenius_two_id [T2Space M] [IsReduced R] (h2 : (2 : R) ≠ 0)
    (hζ : (ζ : R) ^ 4 = -1) (L : FramedLink I M) (hL : (L : Set M).Nonempty) :
    ¬ IsChebyshevFrobenius 2 (LinearMap.id : SkeinModule o R ζ →ₗ[R] SkeinModule o R ζ) := by
  intro h
  obtain ⟨n, b, hb, hLb⟩ : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧
    (L : Set M) = bandSet b := L.exists_bands
  have hn : n ≠ 0 := by
    intro hn
    rw [hLb, (bandSet_eq_empty_iff b).2 hn] at hL
    exact hL.ne_empty rfl
  have h1 := emptyIndicator_map_mk_two hζ h hb L hLb
  rw [LinearMap.id_apply, SkeinModule.emptyIndicator_mk_of_nonempty o R ζ hζ hL] at h1
  have h3 : (-2 : R) = 0 := (pow_eq_zero_iff hn).1 h1.symm
  exact h2 (neg_eq_zero.1 h3)

/-- In `ℂ × ℝ`, over the complex numbers and for `ζ ^ 4 = -1`, the identity of the skein module is
not a Chebyshev-Frobenius map of degree two. -/
theorem not_isChebyshevFrobenius_two_id_complex
    (o : Manifold.Orientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) (ζ : ℂˣ) (hζ : (ζ : ℂ) ^ 4 = -1) :
    ¬ IsChebyshevFrobenius 2 (LinearMap.id : SkeinModule o ℂ ζ →ₗ[ℂ] SkeinModule o ℂ ζ) := by
  refine not_isChebyshevFrobenius_two_id two_ne_zero hζ
    (FramedLink.ofSet _ (bandSet fun _ : Fin 1 => CircleBand.band)) ?_
  rw [FramedLink.coe_ofSet_bandSet CircleBand.isBandFamily_band]
  exact ⟨CircleBand.band (0, 0), 0, 0, 0, by simp, rfl⟩

/-- For `ζ ^ 4 = -1` over a nontrivial ring, a Chebyshev-Frobenius map of degree one is not a
Chebyshev-Frobenius map of degree zero, on a manifold with a framed knot: the coefficients of the
empty link in its value on the knot would be `0` and `2`.  Here `2` is invertible, so not
zero. -/
theorem not_isChebyshevFrobenius_zero_of_one [T2Space M] [Nontrivial R] (h2 : IsUnit (2 : R))
    (hζ : (ζ : R) ^ 4 = -1) {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius 1 f) {β : ℝ × ℝ → M} (hβ : IsBandFamily I fun _ : Fin 1 => β) :
    ¬ IsChebyshevFrobenius 0 f := by
  intro hf'
  have hK := FramedLink.coe_ofSet_bandSet hβ
  have h0 := emptyIndicator_map_mk hζ hf' hβ _ hK
  have h1 := emptyIndicator_map_mk hζ hf hβ _ hK
  rw [h1, Nat.cast_one, Chebyshev.C_one, Nat.cast_zero, Chebyshev.C_zero] at h0
  simp only [coeff_X_zero, pow_one] at h0
  have h3 : (2 : R[X]).coeff 0 = 2 := by
    rw [← map_ofNat (Polynomial.C : R →+* R[X]) 2, coeff_C_zero]
  rw [h3] at h0
  exact h2.ne_zero h0.symm

/-! ### The trivial framed knot -/

/-- The value of a Chebyshev-Frobenius map of degree `N` on the trivial framed knot, here the
round cylinder over the unit circle of the thickened plane: it is `(-ζ²) ^ N + (-ζ⁻²) ^ N` times
the class of the empty link, which is the value of `T_N` at `-ζ² - ζ⁻²`. -/
theorem map_mk_cyl {oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} {N : ℕ}
    {f : SkeinModule (thickenedOrientation oP) R ε →ₗ[R]
      SkeinModule (thickenedOrientation oP) R ζ}
    (hf : IsChebyshevFrobenius N f) (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ))
    (hL : (L : Set ((ℝ × ℝ) × ℝ)) = bandSet (CableSanity.cyl 1)) :
    f (SkeinModule.mk (thickenedOrientation oP) R ε L) =
      ((-(ζ : R) ^ 2) ^ N + (-((ζ⁻¹ : Rˣ) : R) ^ 2) ^ N) •
        SkeinModule.mk (thickenedOrientation oP) R ζ ∅ := by
  rw [hf 1 _ L (CableSanity.isBandFamily_cyl 1) hL]
  exact ThreadingSanity.thread_chebyshev_cyl ζ oP N

/-- If there is a Chebyshev-Frobenius map of degree `N` between the skein modules of the
thickened plane at the parameters `ε` and `ζ`, then the two values of the trivial framed knot
agree: `-(ε² + ε⁻²) [∅] = ((-ζ²) ^ N + (-ζ⁻²) ^ N) [∅]` in the skein module at `ζ`. -/
theorem smul_mk_empty_of_isChebyshevFrobenius {oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    {N : ℕ} {f : SkeinModule (thickenedOrientation oP) R ε →ₗ[R]
      SkeinModule (thickenedOrientation oP) R ζ}
    (hf : IsChebyshevFrobenius N f) :
    (-((ε : R) ^ 2 + ((ε⁻¹ : Rˣ) : R) ^ 2)) • SkeinModule.mk (thickenedOrientation oP) R ζ ∅ =
      ((-(ζ : R) ^ 2) ^ N + (-((ζ⁻¹ : Rˣ) : R) ^ 2) ^ N) •
        SkeinModule.mk (thickenedOrientation oP) R ζ ∅ := by
  have hcyl : CableSanity.cyl 1 = fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => 0) 1 := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [CableSanity.cyl_eq_verticalBand]
  have hL := FramedLink.coe_ofSet_bandSet (CableSanity.isBandFamily_cyl 1)
  have h1 := SkeinModule.mk_roundCylinder (thickenedOrientation oP) R ε (hL.trans (by rw [hcyl]))
  have h2 := map_mk_cyl hf _ hL
  rw [h1, map_neg, map_smul, map_mk_empty hf] at h2
  rw [← h2, neg_smul, pow_two, pow_two]

/-- For `ζ ^ 4 = -1`: if there is a Chebyshev-Frobenius map of degree `N` between the skein
modules of the thickened plane at the parameters `ε` and `ζ`, then
`-(ε² + ε⁻²) = (-ζ²) ^ N + (-ζ⁻²) ^ N` in the ring of coefficients. -/
theorem parameters_of_pow_four {oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} {N : ℕ}
    {f : SkeinModule (thickenedOrientation oP) R ε →ₗ[R]
      SkeinModule (thickenedOrientation oP) R ζ}
    (hf : IsChebyshevFrobenius N f) (hζ : (ζ : R) ^ 4 = -1) :
    -((ε : R) ^ 2 + ((ε⁻¹ : Rˣ) : R) ^ 2) = (-(ζ : R) ^ 2) ^ N + (-((ζ⁻¹ : Rˣ) : R) ^ 2) ^ N := by
  have h := congrArg (SkeinModule.emptyIndicator (thickenedOrientation oP) R ζ hζ)
    (smul_mk_empty_of_isChebyshevFrobenius hf)
  simpa [SkeinModule.emptyIndicator_mk_empty] using h

/-- For `ζ ^ 3 = -1`: if there is a Chebyshev-Frobenius map of degree `N` between the skein
modules of the thickened plane at the parameters `ε` and `ζ`, then
`-(ε² + ε⁻²) = (-ζ²) ^ N + (-ζ⁻²) ^ N` in the ring of coefficients. -/
theorem parameters_of_pow_three {oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} {N : ℕ}
    {f : SkeinModule (thickenedOrientation oP) R ε →ₗ[R]
      SkeinModule (thickenedOrientation oP) R ζ}
    (hf : IsChebyshevFrobenius N f) (hζ : (ζ : R) ^ 3 = -1) :
    -((ε : R) ^ 2 + ((ε⁻¹ : Rˣ) : R) ^ 2) = (-(ζ : R) ^ 2) ^ N + (-((ζ⁻¹ : Rˣ) : R) ^ 2) ^ N := by
  have h := congrArg (SkeinModule.augmentation (thickenedOrientation oP) R ζ hζ)
    (smul_mk_empty_of_isChebyshevFrobenius hf)
  simpa [SkeinModule.augmentation_mk_empty] using h

/-- For `ζ ^ 4 = -1` over a reduced ring: if there is a Chebyshev-Frobenius map of degree two
between the skein modules of the thickened plane at the parameters `ε` and `ζ`, then `ε² = 1`.
This agrees with the sources, where `ζ ^ 4 = -1` has order `N = 2` and `ε = ζ ^ (N ^ 2) = -1`. -/
theorem sq_eq_one_of_isChebyshevFrobenius_two [IsReduced R]
    {oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    {f : SkeinModule (thickenedOrientation oP) R ε →ₗ[R]
      SkeinModule (thickenedOrientation oP) R ζ}
    (hf : IsChebyshevFrobenius 2 f) (hζ : (ζ : R) ^ 4 = -1) : (ε : R) ^ 2 = 1 := by
  have h := parameters_of_pow_four hf hζ
  have hζ' : ((ζ⁻¹ : Rˣ) : R) ^ 4 = -1 := by
    have h1 : (ζ : R) ^ 4 * ((ζ⁻¹ : Rˣ) : R) ^ 4 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hζ] at h1
    linear_combination -h1
  have hε : (ε : R) * ((ε⁻¹ : Rˣ) : R) = 1 := Units.mul_inv ε
  have h2 : ((ε : R) ^ 2 - 1) ^ 2 = 0 := by
    linear_combination (-(ε : R) ^ 2) * h - (ε : R) ^ 2 * hζ - (ε : R) ^ 2 * hζ' -
      ((ε : R) * ((ε⁻¹ : Rˣ) : R) + 1) * hε
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- For `ζ ^ 4 = -1` and `ε ^ 4 = -1` over a ring in which `2 ≠ 0`, there is no Chebyshev-Frobenius
map of degree two between the skein modules of the thickened plane at the parameters `ε` and
`ζ`: the relation between the two parameters in the sources is needed. -/
theorem not_exists_isChebyshevFrobenius_two (h2 : (2 : R) ≠ 0)
    (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hε : (ε : R) ^ 4 = -1)
    (hζ : (ζ : R) ^ 4 = -1) :
    ¬ ∃ f : SkeinModule (thickenedOrientation oP) R ε →ₗ[R]
      SkeinModule (thickenedOrientation oP) R ζ, IsChebyshevFrobenius 2 f := by
  rintro ⟨f, hf⟩
  have h := parameters_of_pow_four hf hζ
  have hζ' : ((ζ⁻¹ : Rˣ) : R) ^ 4 = -1 := by
    have h1 : (ζ : R) ^ 4 * ((ζ⁻¹ : Rˣ) : R) ^ 4 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hζ] at h1
    linear_combination -h1
  have h0 : (ε : R) ^ 2 + ((ε⁻¹ : Rˣ) : R) ^ 2 = 0 := by
    have := SkeinModule.sq_add_inv_sq_eq_zero hε
    simpa [pow_two] using this
  apply h2
  linear_combination h + h0 + hζ + hζ'

/-! ### A framed knot whose framing is not vertical -/

section PlaneTwist

open CableSanity ThreadingSanity

/-- **Three parallel copies of a twisted band are not the cube of its class.**  In the skein
algebra of the Euclidean plane over a domain, at a primitive twelfth root of unity `ζ`, let `K`
be the framed knot swept out by the band with one full twist.  The class of three parallel
copies of the band is not the cube of the class of `K`.  The cube is the class of three copies
of `K` above one another, a framed link with total self-linking number `3`, since the copies are
not linked; any two of the three parallel copies are linked once, which gives the total
self-linking number `9`, and the linear functional `L ↦ (-1) ^ c(L) * (-ζ³) ^ σ(L)` on the skein
module of `ℝ³`, with `c` the number of components and `σ` the total self-linking number modulo
`4`, tells the two classes apart. -/
theorem mk_cable_three_planeTwist_ne_cube [IsDomain R] (hζ : IsPrimitiveRoot ζ 12)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = bandSet fun _ : Fin 1 => planeTwist) :
    SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R ζ
        (cable ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => planeTwist) fun _ => 3) ≠
      (SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R ζ K :
        SkeinAlgebra (Manifold.Orientation.euclidean 2) R ζ) ^ 3 := by
  -- in `ℝ³`: the band, two copies of it at the heights `0` and `10`, and three copies of it at
  -- the heights `0`, `20` and `30`
  have hb := isBandFamily_twist 1
  set b₂ : Fin (1 + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.append (fun _ : Fin 1 => twist 1)
      (fun (_ : Fin 1) p => twist 1 p + EuclideanSpace.single 2 10) with hb₂def
  have hb₂ : IsBandFamily (𝓡 3) b₂ :=
    hb.append_add_vertical (twist_apply_two_sub_le 1) (show (6 : ℝ) < 10 by norm_num)
  have hset₂ : bandSet b₂ = bandSet (fun _ : Fin 1 => twist 1) ∪
      (fun x => x + EuclideanSpace.single 2 10) '' bandSet (fun _ : Fin 1 => twist 1) := by
    rw [hb₂def, bandSet_append, bandSet_comp (fun x => x + EuclideanSpace.single 2 10)
      (fun _ : Fin 1 => twist 1)]
  have hM : ∀ x ∈ bandSet (fun _ : Fin 1 => twist 1), ∀ y ∈ bandSet b₂, x 2 - y 2 ≤ 6 := by
    intro x hx y hy
    rw [hset₂] at hy
    rcases hy with hy | ⟨y', hy', rfl⟩
    · exact twist_apply_two_sub_le 1 x hx y hy
    · have := twist_apply_two_sub_le 1 x hx y' hy'
      simp only [PiLp.add_apply, PiLp.single_apply, if_true]
      linarith
  set b₃ : Fin (1 + (1 + 1)) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.append (fun _ : Fin 1 => twist 1)
      (fun i p => b₂ i p + EuclideanSpace.single 2 20) with hb₃def
  have hb₃ : IsBandFamily (𝓡 3) b₃ :=
    hb.append_add_vertical_of_le hb₂ hM (show (6 : ℝ) < 20 by norm_num)
  have hset₃ : bandSet b₃ = bandSet (fun _ : Fin 1 => twist 1) ∪
      (fun x => x + EuclideanSpace.single 2 20) '' bandSet b₂ := by
    rw [hb₃def, bandSet_append, bandSet_comp (fun x => x + EuclideanSpace.single 2 20) b₂]
  let K₃ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨_, 1, _, hb, rfl⟩
  let U₃ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨_, _, b₂, hb₂, rfl⟩
  let V₃ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨_, _, b₃, hb₃, rfl⟩
  -- the three parallel copies of the band and the three copies above one another have
  -- different classes in the skein module of `ℝ³`
  have hne₃ : SkeinModule.mk (Manifold.Orientation.euclidean 3) R ζ
      (cable (𝓡 3) (fun _ : Fin 1 => twist 1) fun _ => 3) ≠
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R ζ V₃ := by
    have hK₃ : K₃.selfLinking = 1 := by
      rw [← cable_one hb K₃ rfl, selfLinking_cable_twist]
      decide
    have hs : V₃.selfLinking = 3 := by
      rw [FramedLink.selfLinking_union_add_vertical_of_le (L₁ := K₃) (L₂ := U₃) hb rfl hb₂ rfl hM
        (show (6 : ℝ) < 20 by norm_num) hset₃,
        FramedLink.selfLinking_union_add_vertical K₃ U₃ hb rfl (twist_apply_two_sub_le 1)
          (show (6 : ℝ) < 10 by norm_num) hset₂, hK₃]
      decide
    have hc : V₃.numComponentsB = 3 := FramedLink.numComponents_eq hb₃ rfl
    have hu : ((linkingUnit R ζ 1 : Rˣ) : R) = -(ζ : R) ^ 3 := by
      simp [linkingUnit]
    intro h
    have h1 := congrArg (linkingFunctional R ζ hζ.pow_eq_one) h
    rw [linkingFunctional_mk, linkingFunctional_mk, linkingValue, linkingValue,
      numComponents_cable hb, selfLinking_cable_twist, hs, hc, hu, Fin.sum_univ_one,
      show ((((3 : ℕ) : ℤ) ^ 2 * 1 : ℤ) : ZMod 4).val = 1 by decide,
      show (3 : ZMod 4).val = 3 by decide] at h1
    have hne : ∀ l : ℕ, l ≠ 0 → l < 12 → (ζ : R) ^ l ≠ 1 := fun l h0 hl hl1 =>
      hζ.pow_ne_one_of_pos_of_lt h0 hl (Units.ext (by rw [Units.val_pow_eq_pow_val, hl1]; rfl))
    have h12 : (ζ : R) ^ 12 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hζ.pow_eq_one]
      rfl
    have hac : (ζ : R) * ((ζ⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h6 : (ζ : R) ^ 6 + 1 = 0 :=
      (mul_eq_zero.1 (show ((ζ : R) ^ 6 - 1) * ((ζ : R) ^ 6 + 1) = 0 by
        linear_combination h12)).resolve_left (sub_ne_zero.2 (hne 6 (by norm_num) (by norm_num)))
    have h4 : (ζ : R) ^ 4 - (ζ : R) ^ 2 + 1 = 0 :=
      (mul_eq_zero.1 (show ((ζ : R) ^ 2 + 1) * ((ζ : R) ^ 4 - (ζ : R) ^ 2 + 1) = 0 by
        linear_combination h6)).resolve_left fun h' =>
          hne 4 (by norm_num) (by norm_num) (by linear_combination ((ζ : R) ^ 2 - 1) * h')
    have hδ : -(ζ : R) ^ 2 - ((ζ⁻¹ : Rˣ) : R) ^ 2 = -1 := by
      linear_combination (-((ζ⁻¹ : Rˣ) : R) ^ 2) * h4 +
        (((ζ : R) ^ 2 - 1) * (1 + (ζ : R) * ((ζ⁻¹ : Rˣ) : R))) * hac
    rw [hδ] at h1
    exact hne 6 (by norm_num) (by norm_num) (by linear_combination (ζ : R) ^ 3 * h1 + h12)
  -- the splitting of `ℝ³` into the plane and the heights carries them to the thickened plane
  set σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun p => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2) with hσ
  have hsplit : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      σ (x + EuclideanSpace.single 2 c) = Prod.map id (fun t => t + c) (σ x) := by
    intro c x
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [hσ]
    · simp [hσ]
  have hKσ : (K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      σ '' bandSet (fun _ : Fin 1 => twist 1) := by
    rw [hK, ← bandSet_comp σ (fun _ : Fin 1 => twist 1)]
    rfl
  have hheight : ∀ p ∈ (K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)), |p.2| ≤ 3 := by
    intro p hp
    rw [hKσ] at hp
    obtain ⟨x, ⟨i, s, t, ht, rfl⟩, rfl⟩ := hp
    exact abs_twist_apply_two_le 1 ht
  let U : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    ⟨_, _, fun i p => σ (b₂ i p), hb₂.comp_of_preserves contMDiff_splitEuclidean
      injective_splitEuclidean preserves_splitEuclidean, rfl⟩
  let V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    ⟨_, _, fun i p => σ (b₃ i p), hb₃.comp_of_preserves contMDiff_splitEuclidean
      injective_splitEuclidean preserves_splitEuclidean, rfl⟩
  have hUσ : (U : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = σ '' bandSet b₂ := bandSet_comp σ b₂
  have hVσ : (V : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      σ '' (V₃ : Set (EuclideanSpace ℝ (Fin 3))) := bandSet_comp σ b₃
  have hU : (U : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      Prod.map id (fun t => t + 10) '' (K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∪
        (K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
    rw [hUσ, hset₂, hKσ, image_union, image_image, image_image, union_comm]
    congr 1
    exact image_congr fun x _ => hsplit 10 x
  have hV : (V : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      Prod.map id (fun t => t + 20) '' (U : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∪
        (K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
    rw [hVσ, show (V₃ : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₃ from rfl, hset₃, hUσ, hKσ,
      image_union, image_image, image_image, union_comm]
    congr 1
    exact image_congr fun x _ => hsplit 20 x
  have hcable : (cable ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => planeTwist) (fun _ => 3) :
      Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      σ '' (cable (𝓡 3) (fun _ : Fin 1 => twist 1) (fun _ => 3) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [coe_cable isBandFamily_planeTwist, coe_cable hb]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨twist 1 (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, rfl⟩
  -- the cube of the class of `K` is the class of the three copies above one another
  rw [pow_succ, pow_two, SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height _ R ζ (c := 10) ?_ hU,
    SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height _ R ζ (c := 20) ?_ hV]
  · exact SkeinModule.mk_ne_mk_of_image_splitEuclidean R ζ hcable hVσ hne₃
  · intro p hp q hq _
    rw [hU] at hp
    have hq' := abs_le.1 (hheight q hq)
    rcases hp with ⟨p', hp', rfl⟩ | hp
    · have := abs_le.1 (hheight p' hp')
      simp only [Prod.map_snd]
      linarith [this.1, hq'.2]
    · have := abs_le.1 (hheight p hp)
      linarith [this.1, hq'.2]
  · intro p hp q hq _
    have := abs_le.1 (hheight p hp)
    have hq' := abs_le.1 (hheight q hq)
    linarith [this.1, hq'.2]

/-- **On a framed knot whose framing is not vertical the value is not the polynomial of its
class.**  Let `ζ` be a primitive twelfth root of unity of a domain, so that `ζ ^ 4` is a
primitive cube root of unity; the sources then take the degree `3` and `ε = ζ ^ 9`.  A
Chebyshev-Frobenius map of degree `3` between the skein algebras of the Euclidean plane does not
send the class of the framed knot `K` swept out by the band with one full twist to the value
`T_3 ([K]) = [K]³ - 3 [K]` of the polynomial at the class of `K`: its value is `[K³] - 3 [K]`
with `K³` three parallel copies of the band, and these are linked with one another, unlike the
three copies of `K` above one another whose class is the cube `[K]³`.  Compare
`map_curveClass`. -/
theorem map_mk_planeTwist_ne_aeval [IsDomain R] (hζ : IsPrimitiveRoot ζ 12)
    {f : SkeinModule (thickenedOrientation (Manifold.Orientation.euclidean 2)) R ε →ₗ[R]
      SkeinModule (thickenedOrientation (Manifold.Orientation.euclidean 2)) R ζ}
    (hf : IsChebyshevFrobenius 3 f)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = bandSet fun _ : Fin 1 => planeTwist) :
    f (SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R ε K) ≠
      aeval (SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R ζ K :
        SkeinAlgebra (Manifold.Orientation.euclidean 2) R ζ) (Chebyshev.C R 3) := by
  have h3 : Chebyshev.C R 3 = X ^ 3 - (3 : R) • X := by
    have h := Chebyshev.C_add_two R 1
    rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      Chebyshev.C_two, Chebyshev.C_one] at h
    rw [h, smul_eq_C_mul]
    simp only [map_ofNat]
    ring
  rw [map_mk_knot_three hf isBandFamily_planeTwist K hK, h3, map_sub, map_smul, map_pow, aeval_X]
  exact fun h => mk_cable_three_planeTwist_ne_cube hζ hK (sub_left_injective h)

end PlaneTwist

end Skein.ChebyshevFrobeniusSanity

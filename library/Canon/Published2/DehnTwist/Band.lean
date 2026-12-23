/-
Annular bands in surfaces and the Dehn twists along them.
-/
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# Dehn twists along annular bands

An annular band in a surface is an embedded annulus, parametrised by the product of the circle and
the unit interval.  The Dehn twist along it turns the circle at height `t` by the angle `2π f(t)`,
where `f` rises from `0` to `1` across the band, and leaves the points off the band where they are.

The twist is given here as a homeomorphism of the surface, for every band, every angle function and
every number of turns.  `Surface.IsDehnTwist` says of a mapping class that it is the class of a
twist by one turn along a band with a given core.

## Main definitions

* `Published2.DehnTwist.Profile`: the angle functions `f`.
* `Published2.DehnTwist.Profile.turn`: the rotation `exp (2πi f(t))` at height `t`.
* `Published2.DehnTwist.Profile.annulusTwist`: the Dehn twist of the annulus.
* `Published2.DehnTwist.AnnularBand I S`: the annular bands in the surface `S`.
* `Published2.DehnTwist.AnnularBand.core`: the core curve of a band.
* `Published2.DehnTwist.AnnularBand.twist`: the Dehn twist along a band, by a number of turns.
-/

open scoped Manifold ContDiff
open Set Topology Surface.AnnulusExtension Surface.AnnulusSpin

noncomputable section

namespace Published2.DehnTwist

/-- An *angle function* of a Dehn twist: a smooth non-decreasing function `f` on the unit interval
that is `0` near `0` and `1` near `1`.  It is written as a function on the line that is `0` to the
left and `1` to the right of the interval.

See more: paris-braid-groups-artin p.40
See more: standard textbooks
Convention: the function on the interval is continued to the line by its end values. -/
structure Profile where
  /-- The share of a full turn at each height. -/
  toFun : ℝ → ℝ
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- The function does not decrease. -/
  monotone : Monotone toFun
  /-- The function vanishes up to some positive height. -/
  eq_zero : ∃ a, 0 < a ∧ ∀ t ≤ a, toFun t = 0
  /-- The function is `1` from some height below `1` on. -/
  eq_one : ∃ b, b < 1 ∧ ∀ t, b ≤ t → toFun t = 1

namespace Profile

instance : CoeFun Profile fun _ => ℝ → ℝ := ⟨toFun⟩

/-- The rotation by which a Dehn twist with angle function `f` turns the circle at height `t`: the
point `exp (2πi f(t))` of the unit circle.

See more: paris-braid-groups-artin p.40
See more: standard textbooks -/
def turn (f : Profile) (t : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * f t)

/-- The rotation depends continuously on the height. -/
theorem continuous_turn (f : Profile) : Continuous f.turn :=
  Circle.exp.continuous.comp (continuous_const.mul f.contDiff.continuous)

/-- The *Dehn twist of the annulus* `S¹ × [0, 1]` by `n` turns, with angle function `f`: the circle
at height `t` is turned by the angle `2π n f(t)`.

See more: paris-braid-groups-artin p.40
See more: standard textbooks -/
def annulusTwist (f : Profile) (n : ℤ) : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 where
  toFun p := (p.1 * f.turn p.2 ^ n, p.2)
  invFun p := (p.1 * (f.turn p.2 ^ n)⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    have := f.continuous_turn
    fun_prop
  continuous_invFun := by
    have := f.continuous_turn
    fun_prop

/-- The twist of the annulus by `n` turns is a fibrewise rotation with a smooth angle. -/
private theorem exists_annulusTwist_eq (f : Profile) (n : ℤ) :
    ∃ φ : C(ℝ, ℝ), ContDiff ℝ ∞ φ ∧ f.annulusTwist n = rotation φ := by
  refine ⟨⟨fun t => n * (2 * Real.pi * f t), ?_⟩, ?_, Homeomorph.ext fun p => ?_⟩
  · have := f.contDiff.continuous
    fun_prop
  · exact contDiff_const.mul (contDiff_const.mul f.contDiff)
  · refine Prod.ext ?_ rfl
    change p.1 * Circle.exp _ ^ n = p.1 * Circle.exp (n * _)
    rw [Circle.exp_intCast_mul]

/-- The inverse of a twist of the annulus is the twist by the opposite number of turns. -/
theorem annulusTwist_symm (f : Profile) (n : ℤ) :
    (f.annulusTwist n).symm = f.annulusTwist (-n) := by
  refine Homeomorph.ext fun p => Prod.ext ?_ rfl
  change p.1 * (f.turn p.2 ^ n)⁻¹ = p.1 * f.turn p.2 ^ (-n)
  rw [zpow_neg]

/-- The twist fixes the points near the two boundary circles of the annulus. -/
theorem exists_annulusTwist_apply_eq (f : Profile) (n : ℤ) :
    ∃ u v : ℝ, 0 < u ∧ v < 1 ∧ ∀ p : Circle × Icc (0 : ℝ) 1,
      ¬ (u ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ v) → f.annulusTwist n p = p := by
  obtain ⟨u, hu, hfu⟩ := f.eq_zero
  obtain ⟨v, hv, hfv⟩ := f.eq_one
  refine ⟨u, v, hu, hv, fun p hp => Prod.ext ?_ rfl⟩
  change p.1 * f.turn p.2 ^ n = p.1
  have h1 : f.turn p.2 = 1 := by
    by_cases h : (p.2 : ℝ) ≤ u
    · simp [turn, hfu _ h]
    · have h2 : v ≤ (p.2 : ℝ) := by
        by_contra h2
        exact hp ⟨le_of_not_ge h, le_of_not_ge h2⟩
      simp [turn, hfv _ h2]
  rw [h1, one_zpow, mul_one]

end Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S]

/-- An *annular band* in the surface `S`, a Hausdorff smooth manifold: a smooth embedding of the
annulus `S¹ × [0, 1]` in `S`, that is, a smooth topological embedding whose differential is
invertible at every point.  No orientation of `S` is chosen, and the band may touch the boundary
of `S`.

See more: paris-braid-groups-artin p.40
See more: standard textbooks
Convention: the circle is the first factor; the embedding is smooth and need not preserve an orientation. -/
structure AnnularBand [IsManifold I ∞ S] [T2Space S] where
  /-- The parametrisation of the band. -/
  toFun : Circle × Icc (0 : ℝ) 1 → S
  /-- The parametrisation is a topological embedding. -/
  isEmbedding : IsEmbedding toFun
  /-- The parametrisation is smooth. -/
  contMDiff : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ toFun
  /-- The differential of the parametrisation is invertible. -/
  bijective_mfderiv : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I toFun p)

namespace AnnularBand

variable {I S} [IsManifold I ∞ S] [T2Space S]

instance : CoeFun (AnnularBand I S) fun _ => Circle × Icc (0 : ℝ) 1 → S := ⟨toFun⟩

/-- The *core* of an annular band: the closed curve `z ↦ b(z, 1/2)` half-way up the band.

See more: paris-braid-groups-artin p.40 -/
def core (b : AnnularBand I S) (z : Circle) : S :=
  b (z, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Twisting a band and fixing the points off it is a smooth map of the surface. -/
theorem contMDiff_extend_annulusTwist (b : AnnularBand I S) (f : Profile) (n : ℤ) :
    ContMDiff I I ∞ (extend b (f.annulusTwist n)) := by
  have hfin : FiniteDimensional ℝ E := by
    let p₀ : Circle × Icc (0 : ℝ) 1 := (1, ⊥)
    let A : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀ →ₗ[ℝ] TangentSpace I (b p₀) :=
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I b p₀).toLinearMap
    have hA : FiniteDimensional ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    exact (LinearEquiv.ofBijective A (b.bijective_mfderiv p₀)).finiteDimensional
  obtain ⟨u, v, hu, hv, hid⟩ := f.exists_annulusTwist_apply_eq n
  obtain ⟨φ, hφ, hfφ⟩ := f.exists_annulusTwist_eq n
  have hK : IsCompact {p : Circle × Icc (0 : ℝ) 1 | u ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ v} :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact
  have h := contMDiff_extend_joint b.isEmbedding.injective b.contMDiff hK
    (fun p hp => isInteriorPoint_annulus (lt_of_lt_of_le hu hp.1) (lt_of_le_of_lt hp.2 hv))
    (fun p _ => b.bijective_mfderiv p) (Φ := fun _ => f.annulusTwist n)
    (by rw [hfφ]; exact (contMDiff_rotation hφ).comp contMDiff_snd) fun _ p hp => hid p hp
  exact h.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- The *Dehn twist along the annular band* `b` by `n` turns, with angle function `f`: the
homeomorphism of the surface which turns the circle at height `t` of the band by the angle
`2π n f(t)`, so that `b(z, t)` goes to `b(z exp (2πi n f(t)), t)`, and fixes every point off the
band.

See more: paris-braid-groups-artin p.40
See more: standard textbooks
Convention: the direction is that of the parametrisation: `n = 1` gives the positive twist of the second page if the band preserves the orientation with the height first, and the right-handed twist of `Surface.IsDehnTwist` if it does so with the circle first; a negative `n` turns the other way. -/
def twist (b : AnnularBand I S) (f : Profile) (n : ℤ) : S ≃ₜ S :=
  extendHomeomorph b.isEmbedding.injective (f.annulusTwist n)
    (b.contMDiff_extend_annulusTwist f n).continuous
    (by
      rw [Profile.annulusTwist_symm]
      exact (b.contMDiff_extend_annulusTwist f (-n)).continuous)

@[simp]
theorem twist_apply (b : AnnularBand I S) (f : Profile) (n : ℤ) (p : Circle × Icc (0 : ℝ) 1) :
    b.twist f n (b p) = b (f.annulusTwist n p) :=
  extend_apply b.isEmbedding.injective _ p

theorem twist_apply_of_notMem (b : AnnularBand I S) (f : Profile) (n : ℤ) {x : S}
    (hx : x ∉ range b) : b.twist f n x = x :=
  extend_of_notMem _ hx

/-- A homeomorphism is the twist along a band if it is so on the band and off it. -/
theorem eq_twist {b : AnnularBand I S} {f : Profile} {n : ℤ} {F : S ≃ₜ S}
    (h : ∀ p, F (b p) = b (f.annulusTwist n p)) (h' : ∀ x, x ∉ range b → F x = x) :
    F = b.twist f n := by
  refine Homeomorph.ext fun x => ?_
  by_cases hx : x ∈ range b
  · obtain ⟨p, rfl⟩ := hx
    rw [h, twist_apply]
  · rw [h' x hx, b.twist_apply_of_notMem f n hx]

/-- The twists along a band off the marked points with two angle functions are joined by an isotopy
of orientation-preserving diffeomorphisms that fixes the boundary and the marked points. -/
theorem exists_isotopy (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S}
    (hP : Disjoint (range b) P) (f g : Profile) (n : ℤ) :
    ∃ F : ℝ → S ≃ₜ S, (∀ τ, F τ ∈ Surface.diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => F q.1 q.2) ∧
      F 0 = b.twist f n ∧ F 1 = b.twist g n := by
  obtain ⟨a, ha, hfa⟩ := f.eq_zero
  obtain ⟨a', ha', hga⟩ := g.eq_zero
  obtain ⟨c, hc, hfc⟩ := f.eq_one
  obtain ⟨c', hc', hgc⟩ := g.eq_one
  have hfc0 := f.contDiff.continuous
  have hgc0 := g.contDiff.continuous
  let Θ : ℝ → C(ℝ, ℝ) := fun τ =>
    ⟨fun t => n * (2 * Real.pi * ((1 - τ) * f t + τ * g t)), by fun_prop⟩
  have hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.2 := f.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.2 := g.contDiff.comp contDiff_snd
    exact contDiff_const.mul (contDiff_const.mul
      (((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul h2)))
  obtain ⟨F, hF, hFs, hFb, hFo⟩ := exists_rotation_family o b.isEmbedding.injective b.contMDiff
    b.bijective_mfderiv hP (lt_min ha ha') (max_lt hc hc') hΘ
    (fun τ s hs => by
      change Circle.exp (n * (2 * Real.pi * ((1 - τ) * f s + τ * g s))) = 1
      rw [hfa s (hs.trans (min_le_left _ _)), hga s (hs.trans (min_le_right _ _))]
      simp)
    (fun τ s hs => by
      change Circle.exp (n * (2 * Real.pi * ((1 - τ) * f s + τ * g s))) = 1
      rw [hfc s ((le_max_left _ _).trans hs), hgc s ((le_max_right _ _).trans hs)]
      simp)
  refine ⟨F, hF, hFs, eq_twist (fun p => ?_) (hFo 0), eq_twist (fun p => ?_) (hFo 1)⟩
  · rw [hFb]
    refine congrArg b (Prod.ext ?_ rfl)
    change p.1 * Circle.exp (n * (2 * Real.pi * ((1 - 0) * f p.2 + 0 * g p.2))) =
      p.1 * Circle.exp (2 * Real.pi * f p.2) ^ n
    rw [Circle.exp_intCast_mul]
    simp
  · rw [hFb]
    refine congrArg b (Prod.ext ?_ rfl)
    change p.1 * Circle.exp (n * (2 * Real.pi * ((1 - 1) * f p.2 + 1 * g p.2))) =
      p.1 * Circle.exp (2 * Real.pi * g p.2) ^ n
    rw [Circle.exp_intCast_mul]
    simp

/-- The twist along a band off the marked points is an orientation-preserving diffeomorphism that
fixes the boundary pointwise and preserves the marked points. -/
theorem twist_mem_diffeoGroup (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S}
    (hP : Disjoint (range b) P) (f : Profile) (n : ℤ) : b.twist f n ∈ Surface.diffeoGroup o P := by
  obtain ⟨F, hF, -, h0, -⟩ := b.exists_isotopy o hP f f n
  exact h0 ▸ hF 0

end AnnularBand

end Published2.DehnTwist

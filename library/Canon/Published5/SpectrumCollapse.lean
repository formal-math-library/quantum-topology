import Canon.Published5.DiscCoordinate
import Canon.Published5.ManifoldSpectrum
import Canon.Published5.ThetaPlane

/-!
# The collapse map from the Madsen–Tillmann spectrum to the spectrum of manifolds

The `n`-th space of the Madsen–Tillmann spectrum `MTθ(d)` is the Thom space of the complement of the
tautological bundle. Its points are the affine `d`-planes of `ℝ^n` with a `θ`-structure that is
constant, and a point at infinity. Affine planes are closed subsets of `ℝ^n`; this gives a map to
the space `Ψ_θ(ℝ^n)` of all manifolds in `ℝ^n` with a `θ`-structure that are closed subsets, compact
or not, and a map of spectra.

## Main definitions

* `Published5.thomManifold θ n`: the map from the Thom space to `Ψ_θ(ℝ^n)`.
* `Published5.spectrumCollapse θ`: the map of spectra.
-/

open Bundle CategoryTheory CobordismProgram CobordismProgram.MadsenTillmann Filter Metric Real Set
open scoped Topology unitInterval

noncomputable section

namespace Published5

/-- The height `s = 2 t - 1` of the time `t = sigmoid c`. -/
theorem two_mul_sigmoid_sub_one (c : ℝ) : 2 * Real.sigmoid c - 1 = tanh (c / 2) := by
  have h : exp (c / 2) * exp (-c) = exp (-(c / 2)) := by rw [← exp_add]; ring_nf
  have h0 := exp_pos (c / 2)
  have h1 := exp_pos (-c)
  rw [Real.sigmoid_def, tanh_eq, ← h]
  field_simp
  ring

/-- The new coordinate of a vector in the suspension of the disc. -/
theorem raiseVector_last {n : ℕ} (t : I) (v : EuclideanSpace ℝ (Fin n)) :
    raiseVector t v (Fin.last n) = 2 * (t : ℝ) - 1 := by
  simp [raiseVector]

/-- The old coordinates of a vector in the suspension of the disc. -/
theorem raiseVector_castSucc {n : ℕ} (t : I) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    raiseVector t v i.castSucc = √(1 - (2 * (t : ℝ) - 1) ^ 2) * v i := by
  simp [raiseVector]

/-- The new coordinate can have any length up to one. -/
theorem restRadius_raiseVector_last {n : ℕ} (t : I) (v : EuclideanSpace ℝ (Fin n)) :
    restRadius (raiseVector t v) (Fin.last n) = 1 := by
  have h : Finset.Ioi (Fin.last n) = ∅ := Finset.Ioi_eq_empty.2 fun j _ => Fin.le_last j
  rw [restRadius, h, Finset.sum_empty, sub_zero, sqrt_one]

/-- The greatest lengths of the old coordinates shrink as the coordinates do. -/
theorem restRadius_raiseVector_castSucc {n : ℕ} (t : I) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    restRadius (raiseVector t v) i.castSucc = √(1 - (2 * (t : ℝ) - 1) ^ 2) * restRadius v i := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  rw [restRadius, restRadius, ← sqrt_mul ht, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter,
    Fin.sum_univ_castSucc, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  simp only [raiseVector_last, raiseVector_castSucc, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, if_true, mul_pow, sq_sqrt ht, ← mul_ite_zero, ← Finset.mul_sum]
  congr 1
  ring

/-- In the coordinates on the unit ball the suspension adds the coordinate `c`. -/
theorem ballPoint_raiseVector {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ballPoint (raiseVector (unitInterval.sigmoid c) v) =
      addLast n (ballPoint v) + EuclideanSpace.single (Fin.last n) c := by
  have hs : 0 < √(1 - tanh (c / 2) ^ 2) := sqrt_pos.2 (sub_pos.2 (tanh_sq_lt_one _))
  have ht : 2 * ((unitInterval.sigmoid c : I) : ℝ) - 1 = tanh (c / 2) := two_mul_sigmoid_sub_one c
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [ballPoint, restRadius_raiseVector_last, raiseVector_last, ht, div_one, artanh_tanh]
    simp [mul_div_cancel₀]
  · simp only [ballPoint, restRadius_raiseVector_castSucc, raiseVector_castSucc, ht,
      mul_div_mul_left _ _ hs.ne']
    simp

/-- A vector keeps its image in `ℝ^∞` when a coordinate is added. -/
theorem finiteCoordinates_addLast {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    TopCat.finiteCoordinates (n + 1) (addLast n y) = TopCat.finiteCoordinates n y := by
  ext i
  simp only [TopCat.finiteCoordinates_apply]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [dif_pos (h.trans n.lt_succ_self), dif_pos h]
    exact addLast_castSucc n y ⟨i, h⟩
  · rw [dif_pos i.lt_succ_self, dif_neg (lt_irrefl i)]
    exact addLast_last i y
  · rw [dif_neg (by omega), dif_neg h.not_gt]

section Translate

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V W : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Two translations are one by the sum of the vectors. -/
theorem ManifoldSpace.translate_translate (a b : V) (M : ManifoldSpace F E d V) :
    (M.translate a).translate b = M.translate ((a + b : V) : OnePoint V) := by
  have h : ∀ x : V, x - b - a = x - (a + b) := fun x => by abel
  refine ManifoldSpace.ext (Set.ext fun x => ?_) fun q hM hN => ?_
  · exact iff_of_eq (congrArg (· ∈ M.manifold.1) (h x))
  · exact congrArg M.toFun (Subtype.ext (Prod.ext (h q.1) rfl))

/-- Linear embeddings carry translates to translates. -/
theorem ManifoldSpace.push_translate (A : V →L[ℝ] W) (P : W →L[ℝ] V) (hP : Function.LeftInverse P A)
    (a : V) (M : ManifoldSpace F E d V) :
    push A P hP (M.translate a) = (push A P hP M).translate (A a) := by
  refine ManifoldSpace.ext (Set.ext fun x => ?_) fun q hM hN => ?_
  · constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y - a, hy, map_sub A y a⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨y + a, ?_, by rw [map_add, hyx, sub_add_cancel]⟩
      change y + a - a ∈ M.manifold.1
      rwa [add_sub_cancel_right]
  · refine congrArg M.toFun (Subtype.ext (Prod.ext ?_ rfl))
    change P q.1 - a = P (q.1 - A a)
    rw [map_sub, hP]

end Translate

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (n : ℕ)

/-- The plane `θ x` of a point of the `n`-th stage is the same in `ℝ^n` and in `ℝ^(n+1)`. -/
theorem map_thetaPlane {x : X} (hx : x ∈ stage θ n) :
    (thetaPlane θ n x).map (addLast n : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) =
      thetaPlane θ (n + 1) x := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    change TopCat.finiteCoordinates (n + 1) (addLast n y) ∈ (θ x).1
    rwa [finiteCoordinates_addLast]
  · intro (hw : TopCat.finiteCoordinates (n + 1) w ∈ (θ x).1)
    obtain ⟨y, hy⟩ := hx hw
    rw [← hy] at hw
    exact ⟨y, hw, TopCat.finiteCoordinates_injective (n + 1)
      ((finiteCoordinates_addLast y).trans hy)⟩

/-- The plane of a point of the `n`-th stage in `ℝ^(n+1)` is the stabilisation of the one in
`ℝ^n`. -/
theorem stabilise_planeManifold {x : X} (hx : x ∈ stage θ n) :
    stabilise (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d n (planeManifold θ n ⟨x, hx⟩) =
      planeManifold θ (n + 1) ⟨x, stage_mono θ n.le_succ hx⟩ := by
  refine ManifoldSpace.ext (congrArg SetLike.coe (map_thetaPlane θ n hx)) fun q hM hN => ?_
  refine congrArg (TotalSpace.mk x) (Subtype.ext ?_)
  have h := (ManifoldSpace.mem_tangentVectors_of_push (dropLast_addLast n) _ hM).2.2
  change TopCat.finiteCoordinates n (dropLast n q.2) = TopCat.finiteCoordinates (n + 1) q.2
  rw [← finiteCoordinates_addLast, h]

/-- The affine plane of a point `(x, v)` of the disc bundle, for a vector `v` of length less than
one: the plane `θ x`, moved by the image of `v` under the coordinates on the unit ball. For a vector
of length one it is the empty manifold. -/
def discManifold (p : Disc θ n) :
    ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (EuclideanSpace ℝ (Fin n)) :=
  (planeManifold θ n ⟨p.1.1, p.2.1⟩).translate (discCoordinate p.1.2)

/-- The points of the affine plane of `(x, v)` are the sums of the image of `v` with the vectors of
the plane `θ x`. -/
theorem mem_discManifold {p : Disc θ n} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ (discManifold θ n p).manifold.1 ↔
      ‖p.1.2‖ < 1 ∧ u - ballPoint p.1.2 ∈ thetaPlane θ n p.1.1 := by
  rw [discManifold, discCoordinate]
  split_ifs with h
  · exact (and_iff_right h).symm
  · exact ⟨fun hu => hu.elim, fun hu => (h hu.1).elim⟩

/-- The affine planes parallel to `θ x` through the points `c`, where `(x, v)` is a point of the
disc bundle, depend continuously on the parameters when the inner product of `v` with `c` tends to
infinity as `c` does. -/
theorem continuous_translate_planeManifold {P : Type*} [TopologicalSpace P] {p : P → Disc θ n}
    {c : P → OnePoint (EuclideanSpace ℝ (Fin n))} (hp : Continuous p) (hc : Continuous c)
    (h : ∀ a, c a = .infty → ∀ R : ℝ, ∀ᶠ b in 𝓝 a, ∀ u : EuclideanSpace ℝ (Fin n),
      c b = u → R < inner ℝ u (p b).1.2) :
    Continuous fun a => (planeManifold θ n ⟨(p a).1.1, (p a).2.1⟩).translate (c a) := by
  refine ManifoldSpace.continuous_translate hc ((continuous_planeManifold θ n).comp
    ((continuous_fst.comp (continuous_subtype_val.comp hp)).subtype_mk _)) fun a ha K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  filter_upwards [h a ha R] with b hb
  refine Set.disjoint_left.2 fun w hw hwK => ?_
  generalize hcb : c b = u at hw
  cases u with
  | infty => exact hw
  | coe u =>
    have h1 : inner ℝ w (p b).1.2 ≤ R := (real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (p b).2.2.2).trans (hR _ hwK))
    have h2 := (p b).2.2.1 _ (show TopCat.finiteCoordinates n (w - u) ∈ (θ (p b).1.1).1 from hw)
    simp only [TopCat.finiteCoordinates_apply, Fin.is_lt, dif_pos, Fin.eta, PiLp.sub_apply,
      mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h2
    refine h1.not_gt ((hb u hcb).trans_eq ?_)
    simpa [PiLp.inner_apply] using h2.symm

/-- The affine plane of a point of the disc bundle depends continuously on the point. -/
theorem continuous_discManifold : Continuous (discManifold θ n) :=
  continuous_translate_planeManifold θ n continuous_id
    (continuous_discCoordinate.comp (continuous_snd.comp continuous_subtype_val)) fun p hp R =>
      (continuous_snd.comp continuous_subtype_val).continuousAt.eventually
        (eventually_lt_inner_discCoordinate hp p.2.2.2 R)

/-- A vector of length one gives the empty manifold. -/
theorem discManifold_eq_empty {p : Disc θ n} (hp : ‖p.1.2‖ = 1) : discManifold θ n p = .empty := by
  rw [discManifold, discCoordinate, if_neg hp.not_lt]
  rfl

/-- The map from the Thom space to the space `Ψ_θ(ℝ^n)` of manifolds in `ℝ^n` that sends the point
`(x, v)` to its affine plane and the base point to the empty manifold. -/
def thomManifold : C(ThomSpace θ n, ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
    (EuclideanSpace ℝ (Fin n))) where
  toFun := Quot.lift (Sum.elim (discManifold θ n) fun _ => .empty) (by
    rintro _ _ ⟨p, rfl, rfl, hp⟩
    exact discManifold_eq_empty θ n hp)
  continuous_toFun :=
    continuous_quot_lift _ ((continuous_discManifold θ n).sumElim continuous_const)

/-- The affine planes commute with suspension. -/
theorem discManifold_raise (t : I) (p : Disc θ n) : discManifold θ (n + 1) (raise θ t p) =
    suspendManifold (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d n (t, discManifold θ n p) := by
  by_cases h : ‖p.1.2‖ = 1 ∨ t = 0 ∨ t = 1
  · rw [discManifold_eq_empty θ (n + 1) (norm_raise θ t h)]
    let S := manifoldSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
    rcases h with h | rfl | rfl
    · rw [discManifold_eq_empty θ n h]
      exact (S.structMap_base n t).symm
    · exact (S.structMap_zero n _).symm
    · exact (S.structMap_one n _).symm
  · simp only [not_or] at h
    obtain ⟨c, rfl⟩ : t ∈ range unitInterval.sigmoid := by
      rw [unitInterval.range_sigmoid]
      exact ⟨unitInterval.pos_iff_ne_zero.2 h.2.1, unitInterval.lt_one_iff_ne_one.2 h.2.2⟩
    have hp : ‖p.1.2‖ < 1 := p.2.2.2.lt_of_ne h.1
    have hr : ‖(raise θ (unitInterval.sigmoid c) p).1.2‖ < 1 := by
      have h1 : tanh (c / 2) ^ 2 < 1 := tanh_sq_lt_one _
      have h2 : ‖p.1.2‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hp two_ne_zero
      refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
      change ‖raiseVector (unitInterval.sigmoid c) p.1.2‖ ^ 2 < 1
      rw [norm_raiseVector_sq, show 2 * ((unitInterval.sigmoid c : I) : ℝ) - 1 = tanh (c / 2) from
        two_mul_sigmoid_sub_one c]
      nlinarith
    change _ = (ManifoldSpace.push _ _ (dropLast_addLast n) (discManifold θ n p)).translate
      (lastAxis n (loopCoordinate (unitInterval.sigmoid c)))
    rw [loopCoordinate_sigmoid, discManifold, discManifold, discCoordinate, discCoordinate,
      if_pos hp, if_pos hr, ManifoldSpace.push_translate]
    change _ = ((stabilise _ _ d n _).translate _).translate
      (EuclideanSpace.single (Fin.last n) c : EuclideanSpace ℝ (Fin (n + 1)))
    rw [stabilise_planeManifold, ManifoldSpace.translate_translate, ← ballPoint_raiseVector]
    rfl

/-- The **collapse map** from the Madsen–Tillmann spectrum `MTθ(d)` to the spectrum of the spaces
`Ψ_θ(ℝ^n)`, whose points are the `d`-manifolds in `ℝ^n` with a `θ`-structure that are closed as
subsets, compact or not. A point `x` of `X` and a vector `v` orthogonal to the plane `θ x` go to an
affine plane parallel to `θ x`, with the structure that is constant at `x`, and the base point goes
to the empty manifold. Up to homotopy the affine plane is `θ x` moved by `v`.

See more: S. Galatius and O. Randal-Williams, Monoids of moduli spaces of manifolds, Theorem 3.22
Convention: the Thom spaces are those of the unit disc bundles; v moves θx by its image under coordinates on the open unit ball for which the maps commute with the structure maps, and each map is homotopic, through pointed maps, to the one that moves θx by v/√(1-|v|²). -/
def spectrumCollapse : madsenTillmann θ ⟶
    manifoldSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d where
  app := thomManifold θ
  app_base n := rfl
  app_structMap n t z := by
    induction z using Quot.ind with
    | _ a =>
      rcases a with p | u
      · exact discManifold_raise θ n t p
      · exact ((manifoldSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).structMap_base
          n t).symm

end Published5

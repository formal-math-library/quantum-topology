/-
Tests for the notions of `Canon.Surface.Basic`.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Lemmas.Surface.Punctures
import Canon.Lemmas.Surface.Puncture
import Canon.Surface.Basic.Witnesses.Invariants
import Canon.Surface.Basic.Witnesses.Genus
import Canon.Surface.Basic.Witnesses.AllTypes
import Canon.Lemmas.Surface.PlanarType
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Surface.Basic.Witnesses.ProjectivePlane
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Tests for the standard surfaces and for surfaces of type `(g, n, p)`

The first part looks at the subset `Surface.standard g` of `ℝ³`: explicit points on it and off
it, its slice by the plane `z = 0` (the unit circle and `g` small circles, pairwise disjoint and
inside the unit circle), compactness, the cases `g = 0` (the unit sphere) and `g = 1`
(homeomorphic to the torus `Circle × Circle`), its first Betti number `2 g`, and its
orientability as a smooth surface in `ℝ³`.

The second part looks at `Surface.IsOfType`: the sphere, the torus, the closed disc, the annulus,
the pair of pants, the one-holed torus, the plane, the punctured disc and the punctured torus have
the expected types and no other, the real projective plane has no type, the predicate is
invariant under homeomorphism, a surface is compact exactly when it has no punctures, surfaces of
every type exist, removing interior points adds punctures, the genus and the numbers of boundary
circles and of punctures are determined by the topology of the surface, and the type determines
the surface up to homeomorphism, whichever discs and points are removed.
-/

namespace Surface.BasicSanity

open scoped Manifold ContDiff

/-! ### The standard surface -/

/-- Value.  In genus zero the standard surface is the unit sphere of `ℝ³`. -/
theorem standard_zero_eq_sphere :
    standard 0 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  standard_zero

/-- Example.  The point `(1, 0, 0)` of the outer circle lies on every standard surface. -/
theorem outer_point_mem (g : ℕ) : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standard g := by
  simp [standard]

/-- Example.  The point `(2/3, 1/3, 4/9)` lies on the standard surface of genus one. -/
theorem upper_point_mem_standard_one :
    (!₂[2 / 3, 1 / 3, 4 / 9] : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 := by
  simp [standard]
  norm_num

/-- Non-example.  The point `(2/3, 1/3, 1/2)` is not on the standard surface of genus one. -/
theorem point_not_mem_standard_one :
    (!₂[2 / 3, 1 / 3, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∉ standard 1 := by
  simp [standard]
  norm_num

/-- Example.  The point `(1/3, 0, 0)` of the inner circle lies on the standard surface of genus
one. -/
theorem inner_point_mem_standard_one :
    (!₂[1 / 3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 := by
  simp [standard]

/-- Non-example.  The origin, the centre of the hole, is not on the standard surface of genus
one. -/
theorem origin_not_mem_standard_one :
    (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ standard 1 := by
  simp [standard]

/-- Example.  The point `(0, 0, 2/9)` lies on the standard surface of genus two. -/
theorem upper_point_mem_standard_two :
    (!₂[0, 0, 2 / 9] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  simp [standard, Fin.prod_univ_two]
  norm_num

/-- Example.  The point `(1/3, 1/3, 7/27)` lies on the standard surface of genus two. -/
theorem generic_point_mem_standard_two :
    (!₂[1 / 3, 1 / 3, 7 / 27] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  simp [standard, Fin.prod_univ_two]
  norm_num

/-- Example.  The point `(4/9, 1/9, 640/6561)` lies on the standard surface of genus three. -/
theorem generic_point_mem_standard_three :
    (!₂[4 / 9, 1 / 9, 640 / 6561] : EuclideanSpace ℝ (Fin 3)) ∈ standard 3 := by
  simp [standard, Fin.prod_univ_three]
  norm_num

/-- Non-example.  The origin is not on the standard surface of genus two. -/
theorem origin_not_mem_standard_two :
    (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ standard 2 := by
  simp [standard, Fin.prod_univ_two]
  norm_num

/-- Example.  The points `(-1/3, 0, 0)` and `(2/3, 0, 0)` of the two inner circles lie on the
standard surface of genus two. -/
theorem inner_points_mem_standard_two :
    (!₂[-(1 / 3), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 ∧
      (!₂[2 / 3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  constructor
  · simp [standard, Fin.prod_univ_two]
    norm_num
  · simp [standard, Fin.prod_univ_two]
    norm_num

/-- Non-example.  The centres `(-1/2, 0, 0)` and `(1/2, 0, 0)` of the two holes are not on the
standard surface of genus two. -/
theorem centres_not_mem_standard_two :
    (!₂[-(1 / 2), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ standard 2 ∧
      (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ standard 2 := by
  constructor
  · simp [standard, Fin.prod_univ_two]
    norm_num
  · simp [standard, Fin.prod_univ_two]
    norm_num

/-- Property.  The slice of the standard surface by the plane `z = 0` consists of the unit
circle and the `g` circles of radius `1 / (3 g)` about the points `-1 + (2 i + 1) / g` of the
`x`-axis. -/
theorem slice_iff (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) (hq : q 2 = 0) :
    q ∈ standard g ↔ q 0 ^ 2 + q 1 ^ 2 = 1 ∨
      ∃ i : Fin g, (q 0 - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + q 1 ^ 2 = (1 / (3 * (g : ℝ))) ^ 2 := by
  simp only [standard, Set.mem_ofPred_eq, hq]
  rw [eq_comm, zero_pow two_ne_zero, mul_eq_zero, Finset.prod_eq_zero_iff]
  constructor
  · rintro (h | ⟨i, -, h⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨i, by linarith⟩
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨i, Finset.mem_univ i, by linarith⟩

/-- Property.  Each of the small circles of the slice `z = 0` lies strictly inside the unit
circle: its leftmost and rightmost points have abscissa in `(-1, 1)`. -/
theorem hole_inside {g : ℕ} (i : Fin g) :
    -1 < -1 + (2 * (i : ℝ) + 1) / g - 1 / (3 * (g : ℝ)) ∧
      -1 + (2 * (i : ℝ) + 1) / g + 1 / (3 * (g : ℝ)) < 1 := by
  have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have h3 : 1 / (3 * (g : ℝ)) = 1 / 3 * (1 / g) := by field_simp
  have h1 : (2 * (i : ℝ) + 1) / g = (2 * (i : ℝ) + 1) * (1 / g) := by ring
  have hginv : 0 < 1 / (g : ℝ) := by positivity
  have hone : (g : ℝ) * (1 / g) = 1 := by field_simp
  rw [h3, h1]
  constructor
  · nlinarith
  · nlinarith

/-- Property.  The small circles of the slice `z = 0` are pairwise disjoint: the rightmost point
of one lies to the left of the leftmost point of the next. -/
theorem holes_separated {g : ℕ} {i j : Fin g} (hij : i < j) :
    -1 + (2 * (i : ℝ) + 1) / g + 1 / (3 * (g : ℝ)) <
      -1 + (2 * (j : ℝ) + 1) / g - 1 / (3 * (g : ℝ)) := by
  have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h3 : 1 / (3 * (g : ℝ)) = 1 / 3 * (1 / g) := by field_simp
  have h1 : ∀ k : ℝ, (2 * k + 1) / g = (2 * k + 1) * (1 / g) := fun k => by ring
  have hginv : 0 < 1 / (g : ℝ) := by positivity
  rw [h3, h1, h1]
  nlinarith

/-- Non-example.  The centre of each hole is not on the standard surface. -/
theorem centre_not_mem {g : ℕ} (i : Fin g) :
    (!₂[-1 + (2 * (i : ℝ) + 1) / g, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ standard g := by
  intro h
  have h0 : (!₂[-1 + (2 * (i : ℝ) + 1) / g, 0, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  rcases (slice_iff g _ h0).1 h with h | ⟨j, h⟩
  · have hi := hole_inside i
    have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
    have hr : 0 < 1 / (3 * (g : ℝ)) := by positivity
    change (-1 + (2 * (i : ℝ) + 1) / g) ^ 2 + (0 : ℝ) ^ 2 = 1 at h
    nlinarith
  · change (-1 + (2 * (i : ℝ) + 1) / g - (-1 + (2 * (j : ℝ) + 1) / g)) ^ 2 + (0 : ℝ) ^ 2 =
      (1 / (3 * (g : ℝ))) ^ 2 at h
    have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
    have hr : 0 < 1 / (3 * (g : ℝ)) := by positivity
    rcases lt_trichotomy i j with hij | hij | hij
    · have := holes_separated hij
      nlinarith
    · subst hij
      simp only [sub_self] at h
      nlinarith
    · have := holes_separated hij
      nlinarith

/-- Example.  The rightmost point of each small circle is on the standard surface. -/
theorem circle_point_mem {g : ℕ} (i : Fin g) :
    (!₂[-1 + (2 * (i : ℝ) + 1) / g + 1 / (3 * (g : ℝ)), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      standard g := by
  have h0 : (!₂[-1 + (2 * (i : ℝ) + 1) / g + 1 / (3 * (g : ℝ)), 0, 0] :
      EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  refine (slice_iff g _ h0).2 (Or.inr ⟨i, ?_⟩)
  change (-1 + (2 * (i : ℝ) + 1) / g + 1 / (3 * (g : ℝ)) - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 +
    (0 : ℝ) ^ 2 = (1 / (3 * (g : ℝ))) ^ 2
  ring

/-- Property.  The standard surface is symmetric under the reflection in the plane `z = 0`,
which exchanges its two sheets. -/
theorem reflection_mem_iff (g : ℕ) (a b c : ℝ) :
    (!₂[a, b, -c] : EuclideanSpace ℝ (Fin 3)) ∈ standard g ↔
      (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ standard g := by
  simp [standard]

/-- Property.  The standard surface is closed in `ℝ³`. -/
theorem isClosed_standard (g : ℕ) : IsClosed (standard g) :=
  Surface.isClosed_standard g

/-- Property.  The standard surface lies over the closed unit disc of the `(x, y)`-plane. -/
theorem sq_add_sq_le_one {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard g) :
    q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
  have h := (mem_standard_iff_standardEq.1 hq).disc_nonneg
  linarith

/-- Property.  The standard surface lies over the complement of the open holes: the distance of
`(x, y)` from the centre of each hole is at least the radius `1 / (3 g)`. -/
theorem radius_sq_le {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard g) (i : Fin g) :
    (1 / (3 * (g : ℝ))) ^ 2 ≤ (q 0 - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + q 1 ^ 2 := by
  have h := (mem_standard_iff_standardEq.1 hq).standardHole_nonneg i
  unfold standardHole standardCentre standardRadius at h
  linarith

/-- Property.  The standard surface is compact. -/
theorem isCompact_standard (g : ℕ) : IsCompact (standard g) :=
  Surface.isCompact_standard g

/-- Example.  The standard surface of genus one is homeomorphic to the torus
`Circle × Circle`. -/
theorem nonempty_torus_homeomorph_standard_one : Nonempty (Circle × Circle ≃ₜ standard 1) :=
  ⟨torusHomeomorphStandard⟩

/-- Property.  Every point of the standard surface has a neighbourhood homeomorphic to an open
subset of the plane: the standard surface is a closed topological surface. -/
theorem standard_locally_planar (g : ℕ) (x : standard g) :
    ∃ e : OpenPartialHomeomorph (standard g) (EuclideanSpace ℝ (Fin 2)), x ∈ e.source :=
  isPlanarAt_standard g x

/-- Property.  Standard surfaces of different genus are not homeomorphic. -/
theorem standard_homeomorph_iff (g g' : ℕ) : Nonempty (standard g ≃ₜ standard g') ↔ g = g' :=
  ⟨fun ⟨e⟩ => eq_of_homeomorph_standard e, fun h => h ▸ ⟨Homeomorph.refl _⟩⟩

/-- Value.  The first Betti number of the standard surface of genus `g` is `2 g`: there are
`2 g` nowhere vanishing continuous complex functions on it such that every nowhere vanishing
continuous complex function is, for exactly one choice of the integer exponents, a product of
powers of them times the exponential of a continuous function. -/
theorem exists_log_basis_standard (g : ℕ) :
    ∃ V : Fin (2 * g) → standard g → ℂ, (∀ i, Continuous (V i)) ∧ (∀ i x, V i x ≠ 0) ∧
      ∀ f : standard g → ℂ, Continuous f → (∀ x, f x ≠ 0) →
        ∃! n : Fin (2 * g) → ℤ, ∃ φ : standard g → ℂ, Continuous φ ∧
          ∀ x, f x = (∏ i, V i x ^ n i) * Complex.exp (φ x) := by
  obtain ⟨W, h1, h2, h3, h4⟩ : ∃ W : Fin g ⊕ Fin g → standard g → ℂ, ContinuousLog.IsLogBasis W :=
    ⟨_, ContinuousLog.isLogBasis_double (isHoleData_standard g)⟩
  let e : Fin (2 * g) ≃ Fin g ⊕ Fin g := (finCongr (two_mul g)).trans finSumFinEquiv.symm
  have hprod : ∀ (n : Fin (2 * g) → ℤ) (x : standard g),
      ∏ k, W (e k) x ^ n k = ∏ i, W i x ^ n (e.symm i) := fun n x =>
    Fintype.prod_equiv e _ _ fun k => by rw [Equiv.symm_apply_apply]
  refine ⟨fun k => W (e k), fun k => h1 (e k), fun k => h2 (e k), fun f hf hf0 => ?_⟩
  obtain ⟨n, φ, hφ, hfn⟩ := h3 f hf hf0
  refine ⟨fun k => n (e k), ⟨φ, hφ, fun x => ?_⟩, ?_⟩
  · rw [hfn x, hprod]
    simp only [Equiv.apply_symm_apply]
  · rintro m ⟨ψ, hψ, hfm⟩
    have key : (fun i => m (e.symm i)) - n = 0 := by
      refine h4 _ ⟨fun x => φ x - ψ x, hφ.sub hψ, fun x => ?_⟩
      have hx : (∏ i, W i x ^ m (e.symm i)) * Complex.exp (ψ x) =
          (∏ i, W i x ^ n i) * Complex.exp (φ x) := by
        rw [← hfn x, ← hprod, ← hfm x]
      have hn0 : (∏ i, W i x ^ n i) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h2 i x)
      have : ∏ i, W i x ^ ((fun i => m (e.symm i)) - n) i =
          (∏ i, W i x ^ m (e.symm i)) / ∏ i, W i x ^ n i := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (h2 i x) _ _
      rw [this, Complex.exp_sub, eq_div_iff (Complex.exp_ne_zero _), div_mul_eq_mul_div,
        div_eq_iff hn0, hx, mul_comm]
    funext k
    have := congrFun key (e k)
    simp only [Pi.sub_apply, Pi.zero_apply, Equiv.symm_apply_apply] at this
    exact sub_eq_zero.1 this

/-- Property.  The standard surface is a smooth orientable surface: it is a regular level set of
a smooth function on `ℝ³`, and for the resulting smooth structure the inclusion into `ℝ³` is a
smooth immersion and the surface carries an orientation. -/
theorem isOrientable_standard (g : ℕ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) ∧
      (∀ x : standard g, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) x)) ∧
      Manifold.IsOrientableB (𝓡 2) (standard g) :=
  ⟨Surface.contMDiff_standard_val g, Surface.injective_mfderiv_standard_val g,
    ⟨Surface.standardOrientation g⟩⟩

/-! ### Surfaces of type `(g, n, p)` -/

/-- Property.  Without boundary circles and punctures, a surface of genus `g` is a space
homeomorphic to the standard surface of genus `g`. -/
theorem isOfType_zero_zero_iff (S : Type*) [TopologicalSpace S] (g : ℕ) :
    IsOfType S g 0 0 ↔ Nonempty (S ≃ₜ standard g) :=
  ⟨IsOfType.nonempty_homeomorph_standard, fun ⟨e⟩ => isOfType_of_homeomorph_standard e⟩

/-- Example.  The unit sphere of `ℝ³` is a closed surface of genus zero. -/
theorem isOfType_sphere : IsOfType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 0 0 :=
  isOfType_of_homeomorph_standard (Homeomorph.setCongr standard_zero.symm)

/-- Example.  The torus `Circle × Circle` is a closed surface of genus one. -/
theorem isOfType_torus : IsOfType (Circle × Circle) 1 0 0 :=
  Surface.isOfType_torus

/-- Example.  The closed unit disc of the plane has genus zero, one boundary circle and no
punctures. -/
theorem isOfType_closedDisc :
    IsOfType (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 1 0 :=
  isOfType_closedBall_euclidean

/-- Example.  So has the closed unit disc of `ℂ`. -/
theorem isOfType_closedDisc_complex : IsOfType (Metric.closedBall (0 : ℂ) 1) 0 1 0 :=
  isOfType_closedBall_complex

/-- Example.  The plane has genus zero, no boundary circle and one puncture: inverse
stereographic projection identifies it with the unit sphere minus the point `(0, 0, 1)`. -/
theorem isOfType_plane : IsOfType (EuclideanSpace ℝ (Fin 2)) 0 0 1 := by
  have hN : point₃ 0 0 1 ∈ standard 0 := point₃_mem_standard_zero (by norm_num)
  refine ⟨fun j => j.elim0, {⟨point₃ 0 0 1, hN⟩}, fun j => j.elim0, fun i => i.elim0,
    fun j => j.elim0, Finset.card_singleton _, ⟨?_⟩⟩
  have h : ((⋃ j : Fin 0, (Fin.elim0 j : EuclideanSpace ℝ (Fin 2) → standard 0) ''
      Metric.ball 0 1) ∪ (({⟨point₃ 0 0 1, hN⟩} : Finset (standard 0)) : Set (standard 0)))ᶜ =
      {q : standard 0 | (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} := by
    ext q
    simp only [Set.iUnion_of_empty, Set.empty_union, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro rfl
      rfl
    · intro h2
      have hs := mem_standard_zero.1 q.2
      rw [h2] at hs
      have h0 : (q : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
      have h1 : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
      apply Subtype.ext
      refine (point₃_eta _).symm.trans ?_
      rw [h0, h1, h2]
  exact planeHomeomorphPunctured.trans (Homeomorph.setCongr h.symm)

/-- Property.  Removing finitely many points from a closed surface of genus `g` gives a surface
of genus `g` with that many punctures and no boundary circle. -/
theorem isOfType_compl_finset {S : Type*} [TopologicalSpace S] {g : ℕ} (h : IsOfType S g 0 0)
    (V : Finset S) : IsOfType {x : S // x ∉ V} g 0 V.card :=
  h.compl_finset_of_closed V

/-- Example.  The torus minus a point has genus one and one puncture. -/
theorem isOfType_punctured_torus (x : Circle × Circle) :
    IsOfType {y : Circle × Circle // y ≠ x} 1 0 1 := by
  have h := Surface.isOfType_torus.compl_finset_of_closed {x}
  rw [Finset.card_singleton] at h
  exact h.of_homeomorph ((Homeomorph.refl (Circle × Circle)).subtype (fun y => by simp))

/-- Non-example.  The torus is not a closed surface of genus zero. -/
theorem not_isOfType_torus_zero : ¬ IsOfType (Circle × Circle) 0 0 0 :=
  Surface.not_isOfType_torus_zero

/-- Non-example.  The sphere is not a closed surface of genus one. -/
theorem not_isOfType_sphere_one :
    ¬ IsOfType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 0 0 :=
  Surface.not_isOfType_sphere_one

/-- Property.  The type of a surface is invariant under homeomorphism. -/
theorem isOfType_congr {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T)
    (g n p : ℕ) : IsOfType S g n p ↔ IsOfType T g n p :=
  ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

/-- Property.  A surface without punctures is compact. -/
theorem compactSpace_of_isOfType {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) : CompactSpace S := by
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := h
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have hopen : IsOpen ((⋃ j, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g))) := by
    rw [Finset.coe_empty, Set.union_empty]
    exact isOpen_iUnion fun j => (hD j).isOpenMap _ Metric.isOpen_ball
  have : CompactSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ :=
    isCompact_iff_compactSpace.1 hopen.isClosed_compl.isCompact
  exact e.symm.compactSpace

/-- Property.  A surface of genus zero, with any number of boundary circles, is compact exactly
when it has no punctures. -/
theorem compactSpace_iff_of_isOfType_zero {S : Type*} [TopologicalSpace S] {n p : ℕ}
    (h : IsOfType S 0 n p) : CompactSpace S ↔ p = 0 := by
  constructor
  · intro hc
    by_contra hp
    obtain ⟨D, P, hD, -, hDP, hcard, ⟨e⟩⟩ := h
    have hne : (P : Set (standard 0)).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, hcard]
      exact Nat.pos_of_ne_zero hp
    have hM : ∀ x : standard 0, ¬ IsOpen ({x} : Set (standard 0)) :=
      not_isOpen_singleton_of_homeomorph (Homeomorph.setCongr standard_zero.symm)
        not_isOpen_singleton_sphere
    refine not_isCompact_compl_discs_union hM D (fun j => (hD j).continuous) P.finite_toSet hne
      hDP ?_
    have : CompactSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard 0)))ᶜ :=
      e.compactSpace
    exact isCompact_iff_compactSpace.2 this
  · rintro rfl
    exact compactSpace_of_isOfType h

/-- Non-example.  The unit sphere of `ℝ³` is not a sphere with one puncture. -/
theorem not_isOfType_sphere_punctured :
    ¬ IsOfType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 0 1 := by
  intro h
  have hc : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  exact one_ne_zero ((compactSpace_iff_of_isOfType_zero h).1 hc)

/-- Non-example.  The plane is not a surface without punctures, of any genus and with any number
of boundary circles, since it is not compact. -/
theorem not_isOfType_plane (g n : ℕ) : ¬ IsOfType (EuclideanSpace ℝ (Fin 2)) g n 0 := by
  intro h
  have := compactSpace_of_isOfType h
  exact (NoncompactSpace.noncompact_univ (X := EuclideanSpace ℝ (Fin 2))) isCompact_univ

/-- Property.  A surface of any type is a Hausdorff space. -/
theorem t2Space_of_isOfType {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) : T2Space S := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := h
  exact e.symm.t2Space

/-- Non-example.  The empty space is not a closed surface. -/
theorem not_isOfType_empty (g : ℕ) : ¬ IsOfType Empty g 0 0 := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  have hm : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standard g := by simp [standard]
  exact (e.symm ⟨_, hm⟩).elim

/-- Property.  A surface of any type is connected: removing open discs with disjoint closures
and points from the connected standard surface does not disconnect it. -/
theorem connectedSpace_of_isOfType {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) : ConnectedSpace S := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  have : ConnectedSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ :=
    isConnected_iff_connectedSpace.1
      (StandardModel.isConnected_compl_discs_union g D hD hdisj P.finite_toSet hDP)
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- Non-example.  A disjoint union of two non-empty spaces, such as two spheres, is not a surface
of any type, since it is not connected. -/
theorem not_isOfType_sum {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [Nonempty S]
    [Nonempty T] (g n p : ℕ) : ¬ IsOfType (S ⊕ T) g n p := by
  intro h
  have := connectedSpace_of_isOfType h
  rcases isClopen_iff.1 (isClopen_range_inl (X := S) (Y := T)) with h0 | h1
  · exact (Set.range_nonempty (Sum.inl : S → S ⊕ T)).ne_empty h0
  · obtain ⟨t⟩ := ‹Nonempty T›
    have hmem : (Sum.inr t : S ⊕ T) ∈ Set.range (Sum.inl : S → S ⊕ T) := h1 ▸ Set.mem_univ _
    obtain ⟨s, hs⟩ := hmem
    exact Sum.inl_ne_inr hs

/-- Property.  A surface of any genus, with any number of boundary circles, is compact exactly
when it has no punctures: a puncture is a limit of points of the surface, because the standard
surface is locally homeomorphic to the plane. -/
theorem compactSpace_iff_of_isOfType {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) : CompactSpace S ↔ p = 0 := by
  constructor
  · intro hc
    by_contra hp
    obtain ⟨D, P, hD, -, hDP, hcard, ⟨e⟩⟩ := h
    have hne : (P : Set (standard g)).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, hcard]
      exact Nat.pos_of_ne_zero hp
    have hM : ∀ x : standard g, ¬ IsOpen ({x} : Set (standard g)) := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ :=
        IsPlanarAt.exists_mem_ne (StandardModel.exists_chart g x) (hx.mem_nhds rfl)
      exact hyx hy
    refine not_isCompact_compl_discs_union hM D (fun j => (hD j).continuous) P.finite_toSet hne
      hDP ?_
    have : CompactSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ :=
      e.compactSpace
    exact isCompact_iff_compactSpace.2 this
  · rintro rfl
    exact compactSpace_of_isOfType h

/-- Property.  The number of boundary circles and the number of punctures of a surface are
determined by its topology. -/
theorem boundaryCount_punctureCount_unique {S : Type*} [TopologicalSpace S]
    {g n p g' n' p' : ℕ} (h : IsOfType S g n p) (h' : IsOfType S g' n' p') : n = n' ∧ p = p' :=
  h.boundaryCount_punctureCount_eq h'

/-- Property.  The genus of a closed surface is determined by its topology. -/
theorem genus_unique {S : Type*} [TopologicalSpace S] {g g' : ℕ} (h : IsOfType S g 0 0)
    (h' : IsOfType S g' 0 0) : g = g' :=
  h.genus_eq h'

/-- Value.  The first Betti number of a closed surface of genus `g` is `2 g`: on a space of type
`(g, 0, 0)` there are `2 g` nowhere vanishing continuous complex functions such that every
nowhere vanishing continuous complex function is, for exactly one choice of the integer
exponents, a product of powers of them times the exponential of a continuous function. -/
theorem exists_log_basis_of_isOfType {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 0 0) :
    ∃ V : Fin (2 * g) → S → ℂ, (∀ i, Continuous (V i)) ∧ (∀ i x, V i x ≠ 0) ∧
      ∀ f : S → ℂ, Continuous f → (∀ x, f x ≠ 0) →
        ∃! n : Fin (2 * g) → ℤ, ∃ φ : S → ℂ, Continuous φ ∧
          ∀ x, f x = (∏ i, V i x ^ n i) * Complex.exp (φ x) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  obtain ⟨V, hV, hV0, hVf⟩ := exists_log_basis_standard g
  refine ⟨fun i s => V i (e s), fun i => (hV i).comp e.continuous, fun i s => hV0 i (e s),
    fun f hf hf0 => ?_⟩
  obtain ⟨n, ⟨φ, hφ, hn⟩, huniq⟩ :=
    hVf (fun x => f (e.symm x)) (hf.comp e.symm.continuous) (fun x => hf0 _)
  refine ⟨n, ⟨fun s => φ (e s), hφ.comp e.continuous, fun s => ?_⟩, fun m ⟨ψ, hψ, hm⟩ =>
    huniq m ⟨fun x => ψ (e.symm x), hψ.comp e.symm.continuous, fun x => ?_⟩⟩
  · simpa using hn (e s)
  · simpa using hm (e.symm x)

/-- Value.  The standard surface of genus `g` is a closed surface of genus `g` and of no other
genus. -/
theorem isOfType_standard_iff (g g' : ℕ) : IsOfType (standard g) g' 0 0 ↔ g' = g :=
  Surface.isOfType_standard_iff

/-- Value.  The only type of the unit sphere of `ℝ³` is `(0, 0, 0)`. -/
theorem isOfType_sphere_iff (g n p : ℕ) :
    IsOfType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) g n p ↔ g = 0 ∧ n = 0 ∧ p = 0 := by
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := h.boundaryCount_punctureCount_eq isOfType_sphere
    exact ⟨h.genus_eq isOfType_sphere, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact isOfType_sphere

/-- Value.  The only type of the torus `Circle × Circle` is `(1, 0, 0)`. -/
theorem isOfType_torus_iff (g n p : ℕ) :
    IsOfType (Circle × Circle) g n p ↔ g = 1 ∧ n = 0 ∧ p = 0 := by
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := h.boundaryCount_punctureCount_eq Surface.isOfType_torus
    exact ⟨h.genus_eq Surface.isOfType_torus, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact Surface.isOfType_torus

/-- Value.  Whatever its genus, a type of the closed unit disc has one boundary circle and no
puncture: the disc is neither a sphere, nor an annulus, nor a punctured disc. -/
theorem boundaryCount_closedDisc {g n p : ℕ}
    (h : IsOfType (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) g n p) : n = 1 ∧ p = 0 :=
  h.boundaryCount_punctureCount_eq isOfType_closedDisc

/-- Value.  Whatever its genus, a type of the plane has no boundary circle and one puncture. -/
theorem punctureCount_plane {g n p : ℕ} (h : IsOfType (EuclideanSpace ℝ (Fin 2)) g n p) :
    n = 0 ∧ p = 1 :=
  h.boundaryCount_punctureCount_eq isOfType_plane

/-- Property.  A surface has no boundary circle exactly when each of its points has a
neighbourhood homeomorphic to an open subset of the plane. -/
theorem forall_locally_planar_iff {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) :
    (∀ s : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), s ∈ e.source) ↔ n = 0 :=
  h.forall_isPlanarAt_iff

/-- Property.  If a surface with `n` boundary circles is a manifold modelled on a space of
dimension two, then its boundary as a manifold has exactly `n` connected components. -/
theorem card_connectedComponents_boundary {S : Type*} [TopologicalSpace S] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H S] (hE : Module.finrank ℝ E = 2) {g n p : ℕ}
    (h : IsOfType S g n p) : Nat.card (ConnectedComponents (I.boundary S)) = n :=
  h.card_connectedComponents_boundary I hE

/-- Example.  Surfaces of every type exist: for all `g`, `n`, `p` some subspace of the standard
surface of genus `g` has type `(g, n, p)`. -/
theorem exists_isOfType (g n p : ℕ) : ∃ A : Set (standard g), IsOfType A g n p :=
  Surface.exists_isOfType g n p

/-- Property.  The type of a surface is determined by its topology: a space is a surface of genus
`g` with `n` boundary circles and `p` punctures for at most one triple `(g, n, p)`. -/
theorem type_unique {S : Type*} [TopologicalSpace S] {g n p g' n' p' : ℕ}
    (h : IsOfType S g n p) (h' : IsOfType S g' n' p') : g = g' ∧ n = n' ∧ p = p' :=
  h.type_unique h'

/-- Value.  The only type of the closed unit disc is `(0, 1, 0)`; in particular the disc is not
a torus with one boundary circle. -/
theorem isOfType_closedDisc_iff (g n p : ℕ) :
    IsOfType (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) g n p ↔
      g = 0 ∧ n = 1 ∧ p = 0 :=
  isOfType_iff_of_isOfType isOfType_closedDisc

/-- Value.  The only type of the plane is `(0, 0, 1)`. -/
theorem isOfType_plane_iff (g n p : ℕ) :
    IsOfType (EuclideanSpace ℝ (Fin 2)) g n p ↔ g = 0 ∧ n = 0 ∧ p = 1 :=
  isOfType_iff_of_isOfType isOfType_plane

/-- Value.  The only type of the torus minus a point is `(1, 0, 1)`. -/
theorem isOfType_punctured_torus_iff (x : Circle × Circle) (g n p : ℕ) :
    IsOfType {y : Circle × Circle // y ≠ x} g n p ↔ g = 1 ∧ n = 0 ∧ p = 1 :=
  isOfType_iff_of_isOfType (isOfType_punctured_torus x)

/-- Non-example.  The plane is not a punctured torus, although both have no boundary circle and
one puncture: the genus tells them apart. -/
theorem not_isOfType_plane_one : ¬ IsOfType (EuclideanSpace ℝ (Fin 2)) 1 0 1 := fun h =>
  absurd (h.genus_eq_of_isOfType isOfType_plane) one_ne_zero

/-- Example.  For all `g`, `n`, `p` some subspace of the standard surface of genus `g` has type
`(g, n, p)` and no other type, so different triples describe different surfaces. -/
theorem exists_isOfType_iff (g n p : ℕ) :
    ∃ A : Set (standard g), ∀ g' n' p' : ℕ, IsOfType A g' n' p' ↔ g' = g ∧ n' = n ∧ p' = p := by
  obtain ⟨A, hA⟩ := Surface.exists_isOfType g n p
  exact ⟨A, fun g' n' p' => isOfType_iff_of_isOfType hA⟩

/-- Example.  The closed annulus `1/2 ≤ ‖x‖ ≤ 1` of the plane has genus zero, two boundary
circles and no punctures. -/
theorem isOfType_annulus :
    IsOfType ↥{x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} 0 2 0 := by
  have hset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 (1 / 2) =
      {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    ext x
    simp [and_comm]
  exact Surface.isOfType_annulus.of_homeomorph (Homeomorph.setCongr hset)

/-- Value.  The only type of the closed annulus `1/2 ≤ ‖x‖ ≤ 1` is `(0, 2, 0)`. -/
theorem isOfType_annulus_iff (g n p : ℕ) :
    IsOfType ↥{x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} g n p ↔
      g = 0 ∧ n = 2 ∧ p = 0 :=
  isOfType_iff_of_isOfType isOfType_annulus

/-- Non-example.  The closed annulus is not a surface with one boundary circle, so it is not
homeomorphic to the closed disc. -/
theorem not_isOfType_annulus_one (g p : ℕ) :
    ¬ IsOfType ↥{x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} g 1 p := fun h =>
  absurd (h.boundaryCount_eq isOfType_annulus) (by norm_num)

/-- Value.  The surfaces of genus zero with two boundary circles and no punctures are the
annuli: a space has type `(0, 2, 0)` exactly when it is homeomorphic to the cylinder, the product
of the circle and the closed unit interval. -/
theorem isOfType_zero_two_zero_iff (S : Type*) [TopologicalSpace S] :
    IsOfType S 0 2 0 ↔ Nonempty (S ≃ₜ Circle × unitInterval) :=
  Surface.isOfType_iff_nonempty_homeomorph Surface.isOfType_cylinder

/-- Example.  The closed unit disc of the plane minus `k` open round discs, whose closures are
pairwise disjoint and lie in the open unit disc, has genus zero, `k + 1` boundary circles and no
punctures. -/
theorem isOfType_disc_with_holes {k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin 2)) (r : Fin k → ℝ)
    (hr : ∀ i, 0 < r i) (hsub : ∀ i, Metric.closedBall (c i) (r i) ⊆ Metric.ball 0 1)
    (hdisj : Pairwise fun i j =>
      Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))) :
    IsOfType ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, Metric.ball (c i) (r i))
      0 (k + 1) 0 :=
  Surface.isOfType_closedBall_diff_balls c r hr hsub hdisj

/-- Value.  The only type of the pair of pants, the closed unit disc of the plane minus the open
discs of radius `1/4` about `(-1/2, 0)` and `(1/2, 0)`, is `(0, 3, 0)`; in particular the pair of
pants is neither an annulus nor a torus with one boundary circle. -/
theorem isOfType_pants_iff (g n p : ℕ) :
    IsOfType ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      (Metric.ball !₂[-(1 / 2), 0] (1 / 4) ∪ Metric.ball !₂[1 / 2, 0] (1 / 4))) g n p ↔
      g = 0 ∧ n = 3 ∧ p = 0 :=
  isOfType_iff_of_isOfType Surface.isOfType_pants

/-- Example.  The sphere and the closed disc once more, with the ambient spaces written out: the
set of unit vectors of `ℝ³` has type `(0, 0, 0)` and the set of vectors of norm at most one of
the plane has type `(0, 1, 0)`. -/
theorem isOfType_unit_vectors :
    IsOfType ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} 0 0 0 ∧
      IsOfType ↥{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} 0 1 0 := by
  have h3 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      {q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} := by
    ext q
    simp
  have h2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} := by
    ext x
    simp
  exact ⟨isOfType_sphere.of_homeomorph (Homeomorph.setCongr h3),
    isOfType_closedDisc.of_homeomorph (Homeomorph.setCongr h2)⟩

/-- Non-example.  The real projective plane is a closed surface that is not orientable, and it
has no type: if `q` is a quotient map from the unit sphere of `ℝ³` onto a space `Y` whose fibres
are the pairs of antipodal points, then `Y` is a surface of genus `g` with `n` boundary circles
and `p` punctures for no `g`, `n`, `p`. -/
theorem not_isOfType_projectivePlane {Y : Type*} [TopologicalSpace Y]
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : Topology.IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) (g n p : ℕ) : ¬ IsOfType Y g n p :=
  Surface.not_isOfType_of_antipodal hq hfib g n p

/-- Non-example.  A concrete real projective plane: the quotient of the unit sphere of `ℝ³` by
the action of the two unit scalars `1` and `-1` has no type. -/
theorem not_isOfType_sphere_mod_antipodal (g n p : ℕ) :
    ¬ IsOfType (MulAction.orbitRel.Quotient (Metric.sphere (0 : ℝ) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) g n p :=
  Surface.not_isOfType_orbitRel_quotient g n p

/-- Property.  Classification of the surfaces of finite type: two spaces that have a type are
homeomorphic exactly when they have the same genus, the same number of boundary circles and the
same number of punctures.  So the triple `(g, n, p)` is a complete invariant. -/
theorem nonempty_homeomorph_iff_of_isOfType {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] {g n p g' n' p' : ℕ} (h : IsOfType S g n p)
    (h' : IsOfType S' g' n' p') : Nonempty (S ≃ₜ S') ↔ g = g' ∧ n = n' ∧ p = p' :=
  h.nonempty_homeomorph_iff h'

/-- Property.  A space has type `(g, n, p)` exactly when it is homeomorphic to a given space of
type `(g, n, p)`. -/
theorem isOfType_iff_nonempty_homeomorph {S S₀ : Type*} [TopologicalSpace S]
    [TopologicalSpace S₀] {g n p : ℕ} (h₀ : IsOfType S₀ g n p) :
    IsOfType S g n p ↔ Nonempty (S ≃ₜ S₀) :=
  Surface.isOfType_iff_nonempty_homeomorph h₀

/-- Property.  Which discs and which points are removed does not matter: let `M` be a closed
surface of genus `g`, with `n` open discs whose closures are pairwise disjoint and a finite set
`P` of points off the closed discs.  A space has genus `g`, `n` boundary circles and as many
punctures as `P` has points exactly when it is homeomorphic to the complement of the open discs
and of `P` in `M`. -/
theorem isOfType_iff_nonempty_homeomorph_compl {S M : Type*} [TopologicalSpace S]
    [TopologicalSpace M] {g n : ℕ} (h : IsOfType M g 0 0)
    (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (hD : ∀ j, Topology.IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1))
    (P : Finset M) (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) (P : Set M)) :
    IsOfType S g n P.card ↔
      Nonempty (S ≃ₜ ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set M))ᶜ) :=
  Surface.isOfType_iff_nonempty_homeomorph (h.compl_discs D hD hdisj P hDP)

/-- Value.  The one-holed torus: the torus `Circle × Circle` minus the open disc
`Re z + Re w + 3 Re z Re w > 1` around the point `(1, 1)` has genus one, one boundary circle and
no punctures, and this is its only type; in particular it is neither a disc nor a pair of
pants. -/
theorem isOfType_oneHoledTorus_iff (g n p : ℕ) :
    IsOfType ↥{q : Circle × Circle |
      (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1} g n p ↔
      g = 1 ∧ n = 1 ∧ p = 0 :=
  isOfType_iff_of_isOfType Surface.isOfType_oneHoledTorus

/-- Property.  The closed surface need not be the standard one: removing open discs with
pairwise disjoint closures, and finitely many points off the closed discs, from any closed
surface of genus `g` gives a surface of genus `g` with one boundary circle for each disc and one
puncture for each point. -/
theorem isOfType_compl_discs {M : Type*} [TopologicalSpace M] {g n : ℕ} (h : IsOfType M g 0 0)
    (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (hD : ∀ j, Topology.IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1))
    (P : Finset M) (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) (P : Set M)) :
    IsOfType ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set M))ᶜ g n P.card :=
  h.compl_discs D hD hdisj P hDP

/-- Property.  Removing interior points adds punctures: the complement of a finite set `V` of
points of a surface of type `(g, n, p)`, each of which has an open neighbourhood homeomorphic to
an open subset of the plane, is a surface of type `(g, n, p + |V|)`. -/
theorem isOfType_compl_finset_of_interior {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) (V : Finset S)
    (hV : ∀ x ∈ V, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source) :
    IsOfType {x : S // x ∉ V} g n (p + V.card) :=
  h.compl_finset_of_isPlanarAt V hV

/-- Value.  The punctured disc: the closed unit disc of the plane minus its centre has genus
zero, one boundary circle and one puncture, and this is its only type; in particular it is
neither a disc, nor an annulus, nor a plane. -/
theorem isOfType_puncturedDisc_iff (g n p : ℕ) :
    IsOfType ↥{x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} g n p ↔
      g = 0 ∧ n = 1 ∧ p = 1 :=
  isOfType_iff_of_isOfType Surface.isOfType_puncturedDisc

end Surface.BasicSanity

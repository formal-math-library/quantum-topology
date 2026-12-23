/-
Tests for the moduli spaces of holomorphic polygons.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.Links2.WhitneyPolygon.Represents
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons
import Canon.Published2.WhitneyPolygon.Moduli

/-!
# Tests for the moduli spaces of holomorphic polygons

* A polygon represents exactly one class of polygons with given vertices, which is its own class if
  the vertices are its own.
* With three sides at most the vertices do not move, and the polygons with three sides are the
  library's holomorphic triangles.
* The constant rectangles have all conformal types.  The disk in the plane, with sides on the arcs
  between its vertices, has one.
-/

namespace Published2.PolygonModuliSanity

open Complex Metric Set

open HeegaardFloer HeegaardFloer.ModelDisk

open scoped ContDiff Manifold Real

variable {X : Type*} [TopologicalSpace X] {m : ℕ} {P Q : PolygonVertices m}
  {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X} {u : C(closedBall (0 : ℂ) 1, X)}

private theorem ext_angle (h : ∀ i, Q.angle i = P.angle i) : Q = P := by
  obtain ⟨a, _, _⟩ := P
  obtain ⟨b, _, _⟩ := Q
  obtain rfl : b = a := funext h
  rfl

private theorem angle_mem (P : PolygonVertices m) (j : Fin (m + 1)) :
    P.angle j.castSucc ∈ Ioc (P.angle 0 - 2 * π) (P.angle 0) := by
  rw [← P.angle_last]
  exact ⟨P.strictAnti_angle (Fin.castSucc_lt_last j), P.strictAnti_angle.antitone (Fin.zero_le _)⟩

/-! ### The class of a polygon whose vertices move -/

/-- A polygon represents exactly one class of polygons with given vertices. -/
theorem existsUnique_isPolygonRepresentative (h : IsWhitneyPolygon Q T x y u) :
    ∃! φ : PolygonClass P T x y, IsPolygonRepresentative Q u φ :=
  ⟨_, WhitneyPolygon.isPolygonRepresentative_iff.2 ⟨h, rfl⟩, fun _ hφ =>
    (WhitneyPolygon.isPolygonRepresentative_iff.1 hφ).choose_spec.symm⟩

/-- With the vertices of the class this is the class of the polygon. -/
theorem isPolygonRepresentative_self_iff {φ : PolygonClass P T x y} :
    IsPolygonRepresentative P u φ ↔ ∃ h : IsWhitneyPolygon P T x y u, Quot.mk _ ⟨u, h⟩ = φ := by
  rw [WhitneyPolygon.isPolygonRepresentative_iff]
  refine exists_congr fun h => ?_
  have e : WhitneyPolygon.pull P P T x y (Quot.mk _ ⟨u, h⟩) = Quot.mk _ ⟨u, h⟩ :=
    congrArg (Quot.mk _) (Subtype.ext (by
      change u.comp (WhitneyPolygon.moveMap P P) = u
      rw [WhitneyPolygon.moveMap_self, ContinuousMap.comp_id]))
  exact iff_of_eq (congrArg (· = φ) e)

/-! ### Disks and triangles -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X]
  {J : PolygonVertices m → ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}

/-- With three sides at most the vertices do not move: the moduli space consists of the holomorphic
polygons with the given vertices in the class. -/
theorem mem_polygonModuli_iff (hm : m ≤ 2) (φ : PolygonClass P T x y) :
    (Q, u) ∈ polygonModuli I J φ ↔ Q = P ∧ IsHolomorphicPolygon I (J P) P T x y u ∧
      ∃ h : IsWhitneyPolygon P T x y u, Quot.mk _ ⟨u, h⟩ = φ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain rfl : Q = P := ext_angle fun i => by
      by_cases hi : (i : ℕ) < 3
      · exact h1 i hi
      · obtain rfl : i = Fin.last (m + 1) := Fin.ext (by have := i.2; simp; omega)
        rw [Q.angle_last, P.angle_last, h1 0 (by simp)]
    exact ⟨rfl, h2, isPolygonRepresentative_self_iff.1 h3⟩
  · rintro ⟨rfl, h2, h3⟩
    exact ⟨fun _ _ => rfl, h2, isPolygonRepresentative_self_iff.2 h3⟩

/-- The holomorphic polygons with three sides in a class are holomorphic triangles of the library in
the same class. -/
theorem mem_triangleModuli {Tα Tβ Tγ : Set X} {x y v : X} {Q : PolygonVertices 2}
    {J : PolygonVertices 2 → ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    (h : IsWhitneyPolygon WhitneyPolygon.triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u)
    (hu : (Q, u) ∈ polygonModuli I J (Quot.mk _ ⟨u, h⟩ : PolygonClass _ _ _ _)) :
    u ∈ FloerAnalysis.triangleModuli I (J Q)
      (Quot.mk _ ⟨u, WhitneyPolygon.isWhitneyPolygon_triangle_iff.1 h⟩) := by
  obtain ⟨-, ⟨-, -, f, hf, hs, hJ⟩, -⟩ := hu
  have hball : ball (0 : ℂ) 1 ⊆
      closedBall 0 1 \ range fun j => Complex.exp (Q.angle j * Complex.I) := fun z hz =>
    ⟨ball_subset_closedBall hz, by
      rintro ⟨j, rfl⟩
      simp [norm_exp_ofReal_mul_I] at hz⟩
  have e : EqOn (diskExtension u) f (ball 0 1) := fun z hz =>
    (dif_pos (ball_subset_closedBall hz)).trans (hf ⟨z, ball_subset_closedBall hz⟩).symm
  refine ⟨WhitneyPolygon.isWhitneyPolygon_triangle_iff.1 h, rfl, (hs.mono hball).congr e,
    fun z hz => ?_⟩
  have e' : diskExtension u =ᶠ[nhds z] f := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) e
  have key (p : X) (hp : p = f z) : (mfderiv 𝓘(ℝ, ℂ) I f z Complex.I : E) =
      (show E →L[ℝ] E from J Q z p) (mfderiv 𝓘(ℝ, ℂ) I f z (1 : ℂ)) := by
    subst hp
    exact hJ z hz
  rw [e'.mfderiv_eq]
  exact key _ (e hz)

/-! ### Rectangles -/

/-- For almost complex structures the constant rectangles have all conformal types: the fourth
vertex is any point of the arc between the third and the first. -/
theorem mem_polygonModuli_const_iff {P Q : PolygonVertices 3} {T : Fin 4 → Set X} {p : X}
    {J : PolygonVertices 3 → ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : ∀ Q, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (v : TangentSpace I q), J Q z q (J Q z q v) = -v)
    (h : IsWhitneyPolygon P T (fun _ => p) p (.const _ p)) :
    (Q, .const _ p) ∈ polygonModuli I J (Quot.mk _ ⟨.const _ p, h⟩ : PolygonClass P T _ p) ↔
      Q.angle 0 = P.angle 0 ∧ Q.angle 1 = P.angle 1 ∧ Q.angle 2 = P.angle 2 := by
  have hQ : IsWhitneyPolygon Q T (fun _ => p) p (.const _ p) :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun j _ _ _ _ => h.2.2 j _ ⟨le_rfl,
      (P.strictAnti_angle Fin.castSucc_lt_succ).le⟩ (circlePt _) rfl⟩
  constructor
  · exact fun hq => ⟨hq.1 0 (by decide), hq.1 1 (by decide), hq.1 2 (by decide)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i hi => ?_, ⟨hQ, hJ Q, fun _ => p, fun _ => rfl, contMDiffOn_const, fun z _ => ?_⟩,
      WhitneyPolygon.isPolygonRepresentative_iff.2 ⟨hQ, rfl⟩⟩
    · fin_cases i
      exacts [h0, h1, h2, absurd hi (by decide), absurd hi (by decide)]
    · rw [mfderiv_const]
      exact (map_zero (J Q z p)).symm

/-- The inclusion of the disk in the plane is a polygon for the arcs between the vertices. -/
theorem isWhitneyPolygon_incl (P : PolygonVertices m) :
    IsWhitneyPolygon P
      (fun j => (fun t : ℝ => exp (t * Complex.I)) '' Icc (P.angle j.succ) (P.angle j.castSucc))
      (fun i => exp (P.angle i.succ.castSucc * Complex.I)) (exp (P.angle 0 * Complex.I)) incl :=
  ⟨fun _ hz => hz, fun _ _ hz => hz, fun _ t ht _ hz => ⟨t, ht, hz.symm⟩⟩

/-- The inclusion of the disk in the plane, between the arcs of the circle that the vertices cut
out, is a holomorphic polygon of its class, and its vertices have the given positions only. -/
theorem mem_polygonModuli_incl_iff :
    (Q, incl) ∈ polygonModuli 𝓘(ℝ, ℂ) (fun _ _ _ => (Complex.I • .id ℝ ℂ : ℂ →L[ℝ] ℂ))
      (Quot.mk _ ⟨incl, isWhitneyPolygon_incl P⟩ : PolygonClass P _ _ _) ↔ Q = P := by
  constructor
  · rintro ⟨h0, ⟨h, -⟩, -⟩
    have h0 : Q.angle 0 = P.angle 0 := h0 0 (by simp)
    refine ext_angle fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Q.angle_last, P.angle_last, h0]
    | cast i =>
      induction i using Fin.cases with
      | zero => exact h0
      | succ i =>
        refine Circle.exp_injOn_Ioc (by linarith) (h0 ▸ angle_mem Q i.succ) (angle_mem P i.succ)
          (Circle.ext ?_)
        rw [Circle.coe_exp, Circle.coe_exp]
        exact h.2.1 i (circlePt _) rfl
  · rintro rfl
    refine ⟨fun _ _ => rfl,
      ⟨isWhitneyPolygon_incl Q, fun z _ q v => ?_, id, fun _ => rfl, contMDiffOn_id, fun z _ => ?_⟩,
      isPolygonRepresentative_self_iff.2 ⟨_, rfl⟩⟩
    · change Complex.I * (Complex.I * (show ℂ from v)) = -(show ℂ from v)
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · rw [mfderiv_id]
      exact (mul_one Complex.I).symm

end Published2.PolygonModuliSanity

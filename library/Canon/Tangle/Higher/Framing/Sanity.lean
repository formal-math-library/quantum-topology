import Canon.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.StableCylinder
import Canon.Lemmas.Tangle.Higher.GaussExamples
import Canon.Lemmas.Tangle.Higher.FramedCircle
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Tangle.Higher.Stabilize
import Canon.Lemmas.Tangle.Higher.WallSlice
import Canon.Lemmas.Tangle.Higher.Juxtapose
import Canon.Lemmas.Tangle.Higher.Rectilinear
import Canon.Lemmas.Tangle.Higher.TangentSpaceAtKer
import Canon.Lemmas.Tangle.Higher.StableFramingTrivialization
import Canon.Lemmas.Tangle.Higher.ExtremeCodimension
import Canon.Lemmas.Tangle.Higher.HalfSpaceFraming
import Canon.Lemmas.Tangle.Higher.QuadrantFraming
import Canon.Lemmas.Tangle.Higher.TorusFraming
import Canon.Lemmas.Tangle.Higher.FramedPuncturedPlane
import Canon.Lemmas.Tangle.Higher.FramedAxis
import Canon.Lemmas.Tangle.Higher.BoundaryRestriction
import Canon.Lemmas.Tangle.Higher.BasePlane
import Canon.Lemmas.Bordism.Higher.MulAbsGraph

/-!
# Tests for framed submanifolds of framed manifolds

The tests check `HigherTangle.Framing` against Lurie's `k`-framed submanifolds of an `m`-manifold
with an `n`-framing.

*Every ambient manifold.*  The Gauss planes of a framed subset have the dimension of the
codimension; the dimensions of the tangent space, of the stabilising space and the codimension
add up to `n`; the plane at time `0` is orthogonal to the image under the framing of the
stabilised tangent space; at time `1` the homotopy is constant; the part in an open set of a
framed subset is framed.  The base plane is harmless: the Grassmannian is path connected, so
that a subset framed with one base plane of dimension the codimension is framed with every other
one, and a nullhomotopy of the Gauss map that ends at any plane gives a framing with the
prescribed base plane.

*A Euclidean space framed by itself.*  Here the local equations and the tangent space are those
of `Canon.Bordism.Higher`, the Gauss plane is the normal plane, and a framing is a nullhomotopy
of the map of normal planes of a submanifold (`nonempty_self_iff`).  A linear subspace is framed
by the constant homotopy at its orthogonal complement.  A curved example is the open right half
of the unit circle of the plane: its Gauss map, which sends `z` to the line through `z`, is not
constant, and it is deformed to the real axis.  The closed half-line, which is not a submanifold,
has no framing, and neither has the whole unit circle, whose Gauss map has degree two: a closed
curve in the plane is not a `1`-framed submanifold of the plane with its `2`-framing.  A finite
set is framed in the codimension of the whole space.  The round circle of a plane of `ℝ³` is
framed in codimension two.  A wall that a framed submanifold crosses transversely cuts it in a
submanifold of one dimension less, as the horizontal lines cut the right half of the unit circle,
each in one point, and the framing restricts to the slice.  Two framed submanifolds away from
each other are framed together, and homotheties and translations carry framed submanifolds to
framed submanifolds.

*Stabilised framings.*  For a vector space `E` of dimension `m` with a constant `n`-framing, a
linear isomorphism of `E × W` with `V`, the Gauss plane of a subset is the normal plane of the
cylinder over it in `V`, and the subset is framed exactly when the cylinder is.  The unit circle
is framed in the plane for the `3`-framing of the plane, its Gauss map sending `z` to the line
through `(re z, im z, 0)`, although it has no framing for the `2`-framing.  A discontinuous
family of isomorphisms is not a framing, and a stabilised framing exists only when the dimensions
of the manifold and of the stabilising space add up to that of the target.

*Local equations and framings.*  The tangent space is the kernel of the derivative of any one
transverse local equation, at the points of the boundary and at the corners as in the interior,
and the number of equations is determined; a framed manifold is a framed submanifold of itself
of codimension `0`, and each of its points, if it has no boundary, one of codimension the
dimension; the framings of a manifold correspond to the linear trivialisations of the direct sum
of its tangent bundle and a trivial bundle.

*Boundary and corners.*  In a half-space framed by the vector space around it, a hyperplane that
crosses the boundary at any angle is framed, and the boundary, which is not transverse to itself,
is not; a framed submanifold of the half-space restricts to a framed submanifold of the
boundary.  In the product of a quadrant and a Euclidean space the slices through the corner
points are framed, while nothing of positive codimension in a quadrant passes through its corner.

*Curved manifolds.*  A point of the sphere `Sⁿ` with its `(n+1)`-framing, a circle of the
torus, and the unit circle of the punctured plane, which is framed for the framing `v ↦ v z⁻¹` of
the punctured plane and not for the framing by the identity.  For every framing of the plane the
real axis is framed, as its Gauss map is continuous.
-/

namespace HigherTangle

namespace Framing

namespace Sanity

open HigherBord Module StarProjection Bundle

open scoped Manifold ContDiff

/-! ### Consequences of the definition, in every framed manifold -/

section Ambient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {τ : StableFraming I X W V} {c : ℕ} {M₀ : Set X} {P₀ : Submodule ℝ V}

/-- The Gauss map of a framed subset has its values in the Grassmannian of `c`-planes: the Gauss
plane at each of its points has dimension `c`. -/
theorem finrank_gaussPlane (F : Framing τ c M₀ P₀) (x : M₀) :
    finrank ℝ (τ.gaussPlane M₀ x) = c := by
  rw [← F.map_zero x]
  exact (F.toFun x 0).2.2

/-- The dimension of a framed subset.  Let `m`, `n - m` and `n` be the dimensions of the
manifold, of the stabilising space and of the space of the framing, and let `c = n - k` be the
codimension.  The dimension of the tangent space of a framed subset at each of its points,
`n - m` and `c` add up to `n`: the subset has dimension `m - c = k - (n - m)`. -/
theorem finrank_tangentSpaceAt_add [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (F : Framing τ c M₀ P₀) (x : M₀) :
    finrank ℝ (tangentSpaceAt I M₀ x) + finrank ℝ W + c = finrank ℝ V := by
  rw [← finrank_gaussPlane F x]
  exact τ.finrank_gaussPlane_add M₀ x

/-- The plane at time `0` is normal to the submanifold, as the framing sees it: its vectors are
orthogonal to the image under the framing of every tangent vector of the submanifold, stabilised
by any vector of the stabilising space. -/
theorem inner_eq_zero (F : Framing τ c M₀ P₀) (x : M₀) {u : V}
    (hu : u ∈ (F.toFun x 0).toSubmodule) {v : TangentSpace I (x : X)}
    (hv : v ∈ tangentSpaceAt I M₀ x) (w : W) : inner ℝ u (τ.equivAt x (v, w)) = 0 := by
  rw [F.map_zero x] at hu
  exact Submodule.inner_left_of_mem_orthogonal
    (Submodule.mem_map_of_mem (f := (τ.equivAt (x : X) : TangentSpace I (x : X) × W →ₗ[ℝ] V))
      (show (v, w) ∈ (tangentSpaceAt I M₀ x).prod ⊤ from ⟨hv, trivial⟩)) hu

/-- The base plane of a framing of codimension `c` of a non-empty set has dimension `c`. -/
theorem finrank_basePlane (F : Framing τ c M₀ P₀) (hM : M₀.Nonempty) : finrank ℝ P₀ = c := by
  obtain ⟨x, hx⟩ := hM
  rw [← F.map_one ⟨x, hx⟩]
  exact (F.toFun ⟨x, hx⟩ 1).2.2

/-- At time `1` the homotopy takes the same value at all points. -/
theorem toFun_one_eq (F : Framing τ c M₀ P₀) (x y : M₀) : F.toFun x 1 = F.toFun y 1 :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (F.toFun x 1).2.1
    (F.toFun y 1).2.1).mpr ((F.map_one x).trans (F.map_one y).symm))

/-- The part of a framed submanifold in an open set of the ambient manifold is framed. -/
theorem nonempty_inter_of_isOpen (F : Framing τ c M₀ P₀) {U : Set X} (hU : IsOpen U) :
    Nonempty (Framing τ c (M₀ ∩ U) P₀) :=
  ⟨{ isSubmanifold := fun x hx => (F.isSubmanifold x hx.1).imp fun G hG =>
       (isLocalEquationAt_inter_iff hU hx.2 G).mpr hG
     toFun := fun x t => F.toFun ⟨x.1, x.2.1⟩ t
     continuous_toFun := F.continuous_toFun.comp
       (((continuous_subtype_val.comp continuous_fst).subtype_mk fun p => p.1.2.1).prodMk
         continuous_snd)
     map_zero := fun x => by
       rw [StableFraming.gaussPlane, tangentSpaceAt_inter_of_isOpen hU x.2.2]
       exact F.map_zero ⟨x.1, x.2.1⟩
     map_one := fun x => F.map_one ⟨x.1, x.2.1⟩ }⟩

/-- The empty set is framed, in every framed manifold, in every codimension and with every base
plane. -/
theorem nonempty_empty (τ : StableFraming I X W V) (c : ℕ) (P₀ : Submodule ℝ V) :
    Nonempty (Framing τ c (∅ : Set X) P₀) :=
  ⟨{ isSubmanifold := fun _ h => h.elim
     toFun := fun x => x.2.elim
     continuous_toFun := continuous_of_const fun p => p.1.2.elim
     map_zero := fun x => x.2.elim
     map_one := fun x => x.2.elim }⟩

/-- The base plane is harmless.  The Grassmannian is path connected, and a framing followed by a
path of planes from its base plane to another plane is a framing with that plane as base plane:
a subset that is framed with one base plane of dimension `c` is framed with every other one. -/
theorem nonempty_iff_of_finrank_eq {P₁ : Submodule ℝ V} (h₀ : finrank ℝ P₀ = c)
    (h₁ : finrank ℝ P₁ = c) : Nonempty (Framing τ c M₀ P₀) ↔ Nonempty (Framing τ c M₀ P₁) :=
  Framing.nonempty_congr h₀ h₁

/-- A nullhomotopy of the Gauss map may be taken to end at any plane: a subset has a framing
with some base plane, that is, its Gauss map is homotopic to a constant map, exactly when it has
a framing with a given plane of dimension `c` as base plane. -/
theorem exists_nonempty_iff {P₁ : Submodule ℝ V} (h₁ : finrank ℝ P₁ = c) :
    (∃ P : Submodule ℝ V, Nonempty (Framing τ c M₀ P)) ↔ Nonempty (Framing τ c M₀ P₁) :=
  Framing.exists_nonempty_iff h₁

omit [FiniteDimensional ℝ V] in
/-- A framing of a manifold stabilised by `W` with values in `V` exists only when the dimensions
of the manifold and of `W` add up to the dimension of `V`: an `n`-framing of an `m`-manifold is
stabilised by a space of dimension `n - m`. -/
theorem finrank_add_of_stableFraming [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (τ : StableFraming I X W V) (x : X) : finrank ℝ E + finrank ℝ W = finrank ℝ V := by
  rw [← finrank_prod]
  exact (τ.equivAt x).toLinearEquiv.finrank_eq

end Ambient

/-! ### A Euclidean space framed by itself -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {c : ℕ} {M : Set E} {P₀ : Submodule ℝ E}

/-- In a Euclidean space framed by itself the Gauss plane of a subset is its normal plane, the
orthogonal complement of the tangent space. -/
theorem gaussPlane_self (M : Set E) (x : E) :
    (StableFraming.self E).gaussPlane M x = (tangentSpace M x)ᗮ :=
  StableFraming.gaussPlane_self M x

/-- In a Euclidean space framed by itself, a framing of a subset is what it is for Lurie in the
case `m = n` without boundary: the subset has local equations with values in `ℝ^c`, and the map
of its normal planes to the Grassmannian is homotopic to the constant map at the base plane. -/
theorem nonempty_self_iff :
    Nonempty (Framing (StableFraming.self E) c M P₀) ↔
      (∀ x ∈ M, ∃ G : E → Fin c → ℝ, IsLocalEquation M x G) ∧
        ∃ h : M × unitInterval → RealGrassmannian c E, Continuous h ∧
          (∀ x : M, (h (x, 0)).toSubmodule = (tangentSpace M (x : E))ᗮ) ∧
            ∀ x : M, (h (x, 1)).toSubmodule = P₀ :=
  ⟨fun ⟨F⟩ => ⟨F.exists_isLocalEquation, fun p => F.toFun p.1 p.2, F.continuous_toFun,
    F.map_zero_eq, F.map_one⟩,
   fun ⟨h1, h, hc, h0, h1'⟩ => ⟨Framing.ofEuclidean h1 (fun x t => h (x, t)) hc h0 h1'⟩⟩

/-- A subset with a framing of codimension `c` of a space of dimension `c + k` is a submanifold
of dimension `k`. -/
theorem isSubmanifold (F : Framing (StableFraming.self E) c M P₀) {k : ℕ}
    (h : c + k = finrank ℝ E) : IsSubmanifold k M := fun x hx =>
  let ⟨G, hG⟩ := F.exists_isLocalEquation x hx
  ⟨c, G, h, hG⟩

/-- The tangent spaces of a subset with a framing of codimension `c` have codimension `c`. -/
theorem finrank_tangentSpace_add (F : Framing (StableFraming.self E) c M P₀) (x : M) :
    finrank ℝ (tangentSpace M (x : E)) + c = finrank ℝ E := by
  have h := Submodule.finrank_add_finrank_orthogonal (tangentSpace M (x : E))
  rw [← F.map_zero_eq x] at h
  have hc : finrank ℝ (F.toFun x 0).toSubmodule = c := (F.toFun x 0).2.2
  rw [hc] at h
  exact h

/-! ### Linear subspaces -/

/-- A linear subspace is framed by the constant homotopy at its orthogonal complement. -/
theorem nonempty_submodule (K : Submodule ℝ E) :
    Nonempty (Framing (StableFraming.self _) (finrank ℝ Kᗮ) (K : Set E) Kᗮ) :=
  ⟨Framing.ofEuclidean
     (isSubmanifold := fun x _ => exists_isLocalEquation_submodule K rfl x)
     (toFun := fun _ _ => ⟨Kᗮ.starProjection, isStarProjection_starProjection, by
       rw [Submodule.range_starProjection]⟩)
     (continuous_toFun := continuous_const)
     (map_zero := fun x => (Submodule.range_starProjection Kᗮ).trans
       (congrArg Submodule.orthogonal (tangentSpace_submodule K x.2)).symm)
     (map_one := fun _ => Submodule.range_starProjection Kᗮ)⟩

/-- Every framing of a linear subspace starts at its orthogonal complement: the Gauss map of a
plane is constant. -/
theorem toFun_zero_submodule (K : Submodule ℝ E)
    (F : Framing (StableFraming.self _) c (K : Set E) P₀) (x : K) :
    (F.toFun x 0).toSubmodule = Kᗮ := by
  rw [F.map_zero_eq x, tangentSpace_submodule K x.2]

/-! ### A curved example -/

/-- The straight path from the square of a point of the right half of the unit circle to `1`
does not pass through the origin. -/
theorem halfCircle_path_ne_zero {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) (t : unitInterval) :
    (1 - (t : ℂ)) * z ^ 2 + (t : ℂ) ≠ 0 := by
  intro h
  have hn : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have him := congrArg Complex.im h
  have hre' := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re, sq, Complex.mul_re, Complex.add_re,
    Complex.zero_im, Complex.zero_re] at him hre'
  have h1 : (1 - (t : ℝ)) * (z.re * z.im) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have : (t : ℝ) = 1 := by linarith
    rw [this] at hre'
    linarith
  · have h3 : z.im = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · exact absurd h4 hre.ne'
      · exact h4
    rw [h3] at hre' hn
    simp only [mul_zero, sub_zero, zero_mul, add_zero] at hre' hn
    rw [hn] at hre'
    linarith

/-- A curved example: the open right half of the unit circle of the plane is framed, with base
line the real axis.  The homotopy moves the normal line at `z`, the line through `z`, to the real
axis along the straight path from `z ^ 2` to `1` in the circle of lines of the plane.  (The whole
circle has no framing, see `isEmpty_circle`.) -/
theorem nonempty_halfCircle :
    Nonempty (Framing (StableFraming.self _) 1 (Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re})
      (ℝ ∙ (1 : ℂ))) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hn : ∀ x : ↥(Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}), ‖(x : ℂ)‖ = 1 := fun x =>
    mem_sphere_zero_iff_norm.1 x.2.1
  let w : ↥(Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) → unitInterval → ℂ := fun x t =>
    (1 - (t : ℂ)) * (x : ℂ) ^ 2 + (t : ℂ)
  have hw : ∀ x t, w x t ≠ 0 := fun x t => halfCircle_path_ne_zero (hn x) x.2.2 t
  let c : ↥(Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) → unitInterval → ℂ := fun x t =>
    w x t / (‖w x t‖ : ℂ)
  have hc : ∀ x t, ‖c x t‖ = 1 := fun x t => by
    simp only [c, norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr (hw x t))
  have hwc : Continuous fun p : ↥(Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) × unitInterval =>
      w p.1 p.2 := by
    have ht : Continuous fun p : ↥(Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) × unitInterval =>
        ((p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
    have hx : Continuous fun p : ↥(Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) × unitInterval =>
        (p.1 : ℂ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul (hx.pow 2)).add ht
  have hcc : Continuous fun p : ↥(Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) × unitInterval =>
      c p.1 p.2 :=
    hwc.div (Complex.continuous_ofReal.comp hwc.norm) fun p => by
      simpa using hw p.1 p.2
  refine ⟨Framing.ofEuclidean
            (isSubmanifold := fun x hx => ⟨circleEq, (isLocalEquation_inter_iff hU hx.2 _).mpr
              (isLocalEquation_circle (mem_sphere_zero_iff_norm.1 hx.1))⟩)
            (toFun := fun x t => ⟨lineProj (c x t), isStarProjection_lineProj (hc x t),
              finrank_range_lineProj (hc x t)⟩)
            (continuous_toFun := Continuous.subtype_mk (continuous_lineProj.comp hcc) _)
            (map_zero := fun x => ?_)
            (map_one := fun x => ?_)⟩
  · have h0 : c x 0 = (x : ℂ) ^ 2 := by
      simp [c, w, hn x]
    show (lineProj (c x 0)).range = _
    rw [h0, tangentSpace_inter_of_isOpen hU x.2.2, orthogonal_tangentSpace_circle (hn x)]
  · have h1 : c x 1 = 1 := by
      simp [c, w]
    show (lineProj (c x 1)).range = _
    rw [h1]
    simpa using range_lineProj_sq (z := 1) (by simp)

/-- The Gauss map of the right half of the unit circle is not constant: every framing of it
starts, at the point `z`, at the line through `z`. -/
theorem toFun_zero_halfCircle (P₀ : Submodule ℝ ℂ)
    (F : Framing (StableFraming.self _) 1 (Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) P₀)
    (z : ↥(Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re})) :
    (F.toFun z 0).toSubmodule = ℝ ∙ (z : ℂ) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2.1
  rw [F.map_zero_eq z, tangentSpace_inter_of_isOpen hU z.2.2, orthogonal_tangentSpace_circle hz,
    range_lineProj_sq hz]

/-! ### Finite sets -/

/-- A finite subset of `E` is framed in codimension `dim E`, with the whole space as base plane:
the normal plane of a point is the whole space, and the Grassmannian of planes of the full
dimension is a point.  (The objects of the tangle categories in the case of Example 4.4.5.) -/
theorem nonempty_finite {S : Set E} (hS : S.Finite) :
    Nonempty (Framing (StableFraming.self _) (finrank ℝ E) S ⊤) := by
  have key : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      S ∩ U = {z | (ContinuousLinearMap.id ℝ E) z = x} ∩ U := fun x hx => by
    refine ⟨(S \ {x})ᶜ, (hS.subset Set.sdiff_subset).isClosed.isOpen_compl, by simp, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      not_and, not_not, ContinuousLinearMap.id_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨h hz, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨hx, h⟩
  refine ⟨Framing.ofEuclidean
            (isSubmanifold := fun x hx => ?_)
            (toFun := fun _ _ => ⟨(⊤ : Submodule ℝ E).starProjection,
              isStarProjection_starProjection, by
                rw [Submodule.range_starProjection, finrank_top]⟩)
            (continuous_toFun := continuous_const)
            (map_zero := fun x => ?_)
            (map_one := fun _ => Submodule.range_starProjection ⊤)⟩
  · obtain ⟨U, hU, hxU, hSU⟩ := key x hx
    obtain ⟨F, hF, -⟩ := exists_isLocalEquation_of_linear rfl (ContinuousLinearMap.id ℝ E)
      Function.surjective_id x hU hSU hxU
    exact ⟨F, hF⟩
  · obtain ⟨U, hU, hxU, hSU⟩ := key x x.2
    have h := tangentSpace_eq_ker_of_linear (ContinuousLinearMap.id ℝ E)
      Function.surjective_id (x : E) hU hSU hxU x.2
    show ((⊤ : Submodule ℝ E).starProjection).range = _
    rw [Submodule.range_starProjection, h]
    have : LinearMap.ker ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ :=
      LinearMap.ker_eq_bot.mpr Function.injective_id
    rw [this, Submodule.bot_orthogonal_eq_top]

/-- In the codimension of the whole space a set has at most one framing: the Grassmannian of
planes of the full dimension is a point, so that a framing of a finite set carries no data beyond
the set, and the framed finite subsets form a configuration space. -/
theorem subsingleton_of_finrank (S : Set E) (P₀ : Submodule ℝ E) :
    Subsingleton (Framing (StableFraming.self _) (finrank ℝ E) S P₀) := by
  have key : ∀ P Q : RealGrassmannian (finrank ℝ E) E, P = Q := by
    have hid : ∀ P : RealGrassmannian (finrank ℝ E) E, ∀ x : E, P.1 x = x := fun P x => by
      have htop : P.1.range = ⊤ := Submodule.eq_top_of_finrank_eq P.2.2
      obtain ⟨y, rfl⟩ : x ∈ P.1.range := htop ▸ Submodule.mem_top
      exact congrArg (fun T : E →L[ℝ] E => T y) P.2.1.isIdempotentElem.eq
    exact fun P Q => Subtype.ext (ContinuousLinearMap.ext fun x => (hid P x).trans (hid Q x).symm)
  refine ⟨fun F G => ?_⟩
  rcases F with ⟨h1, f, h2, h3, h4⟩
  rcases G with ⟨h1', g, h2', h3', h4'⟩
  have hfg : f = g := funext fun x => funext fun t => key _ _
  subst hfg
  rfl

/-! ### Circles in space, cylinders and hyperplanes -/

/-- The round circle of the horizontal plane of `ℝ³` is framed in codimension `2`, with the
horizontal plane as base plane, although the same circle has no framing inside the plane: the
tangent direction is turned into the vertical direction, and the planes of the framing are the
orthogonal complements. -/
theorem nonempty_spaceCircle :
    ∃ Q : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ w, w ∈ Q ↔ w 2 = 0) ∧
        Nonempty (Framing (StableFraming.self _) 2
          {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0} Q) :=
  ⟨_, mem_orthogonal_span_single_two, ⟨spaceCircleFraming⟩⟩

/-- The Gauss map of the round circle in `ℝ³`: every framing starts, at the point `(x, y, 0)`,
at the plane orthogonal to the tangent vector `(-y, x, 0)`. -/
theorem toFun_zero_spaceCircle {Q : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    (F : Framing (StableFraming.self _) 2
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0} Q)
    (v : ↥{v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0}) :
    (F.toFun v 0).toSubmodule =
      (ℝ ∙ (!₂[-(v : EuclideanSpace ℝ (Fin 3)) 1, (v : EuclideanSpace ℝ (Fin 3)) 0, 0] :
        EuclideanSpace ℝ (Fin 3)))ᗮ := by
  rw [F.map_zero_eq v]
  exact congrArg Submodule.orthogonal (tangentSpace_spaceCircle v.2)

/-- The Gauss map of the round circle in `ℝ³` is not constant: a framing starts at different
planes at the points `(1, 0, 0)` and `(0, 1, 0)`. -/
theorem exists_toFun_zero_spaceCircle_ne {Q : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    (F : Framing (StableFraming.self _) 2
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0} Q) :
    ∃ x y : ↥{v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0},
      F.toFun x 0 ≠ F.toFun y 0 := by
  have hx : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0} := by simp
  have hy : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0} := by simp
  refine ⟨⟨_, hx⟩, ⟨_, hy⟩, fun h => ?_⟩
  have h1 := toFun_zero_spaceCircle F ⟨_, hx⟩
  have h2 := toFun_zero_spaceCircle F ⟨_, hy⟩
  rw [h] at h1
  have hm : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      (F.toFun ⟨_, hy⟩ 0).toSubmodule := by
    rw [h1, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  rw [h2, Submodule.mem_orthogonal_singleton_iff_inner_right] at hm
  simp [EuclideanSpace.inner_eq_star_dotProduct] at hm

/-- The cylinder over a framed subset is framed in the same codimension.  Let `φ` be a linear
isometric embedding of `E` into `E'`; the preimage of `M` under the adjoint of `φ`, the
orthogonal projection of `E'` onto `E`, is the cylinder over `M`, and it is framed with base
plane the image of `P₀`. -/
theorem nonempty_cylinder {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (φ : E →ₗᵢ[ℝ] E') (F : Framing (StableFraming.self _) c M P₀) :
    Nonempty (Framing (StableFraming.self _) c
      (ContinuousLinearMap.adjoint φ.toContinuousLinearMap ⁻¹' M) (P₀.map φ.toLinearMap)) :=
  ⟨F.cylinder φ⟩

/-- The cylinder over the origin of `E` along a linear isometric embedding `φ` of `E` into `E'`,
the orthogonal complement of the image of `φ`, is framed in codimension `dim E` with base plane
the image of `φ`. -/
theorem nonempty_cylinder_origin {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (φ : E →ₗᵢ[ℝ] E') :
    Nonempty (Framing (StableFraming.self _) (finrank ℝ E)
      (ContinuousLinearMap.adjoint φ.toContinuousLinearMap ⁻¹' {0}) φ.toLinearMap.range) := by
  obtain ⟨F⟩ := nonempty_finite (E := E) (Set.finite_singleton 0)
  have h := nonempty_cylinder φ F
  rwa [Submodule.map_top] at h

/-- The cylinder over the unit circle of the complex plane, placed in `ℝ³` as the horizontal
plane, is the surface `x² + y² = 1`, and it is framed in codimension one with base line the
vertical axis, although the circle itself has no framing in the plane (`isEmpty_circle`): the
converse of `nonempty_cylinder` fails. -/
theorem exists_cylinder_circle :
    ∃ φ : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ w, w ∈ ContinuousLinearMap.adjoint φ.toContinuousLinearMap ⁻¹' Metric.sphere (0 : ℂ) 1 ↔
        w 0 ^ 2 + w 1 ^ 2 = 1) ∧
      Nonempty (Framing (StableFraming.self _) 1
        (ContinuousLinearMap.adjoint φ.toContinuousLinearMap ⁻¹' Metric.sphere (0 : ℂ) 1)
        (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) :=
  ⟨planeInSpace, fun w => by rw [preimage_adjoint_planeInSpace_sphere]; rfl, by
    rw [preimage_adjoint_planeInSpace_sphere]
    exact ⟨circleCylinderFraming⟩⟩

/-- The Gauss map of the cylinder over the circle: every framing starts, at the point
`(x, y, z)`, at the line through the radial vector `(x, y, 0)`. -/
theorem toFun_zero_circleCylinder {Q : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    (F : Framing (StableFraming.self _) 1 {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1} Q)
    (v : ↥{v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1}) :
    (F.toFun v 0).toSubmodule =
      ℝ ∙ (!₂[(v : EuclideanSpace ℝ (Fin 3)) 0, (v : EuclideanSpace ℝ (Fin 3)) 1, 0] :
        EuclideanSpace ℝ (Fin 3)) := by
  rw [F.map_zero_eq v]
  exact (congrArg Submodule.orthogonal (tangentSpace_circleCylinder v.2)).trans
    (Submodule.orthogonal_orthogonal _)

/-- One more dimension.  Let `φ` be a linear isometric embedding of `E` into `E'` and `u` a unit
vector of `E'` orthogonal to the image of `φ`.  A framing of `M` of codimension `c` gives a
framing of codimension `c + 1` of the copy of `M` in the hyperplane orthogonal to `u`, with base
plane the span of the image of `P₀` and `u`; its plane at a point and a time is the span of `u`
and the image of the plane of the given framing at the corresponding point.  This is what a
linear inclusion of `ℝ^(n-k)` in `ℝ^(n-k+1)` does to a `k`-framed submanifold. -/
theorem exists_hyperplane {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (φ : E →ₗᵢ[ℝ] E') {u : E'} (hu : ‖u‖ = 1)
    (hφu : ContinuousLinearMap.adjoint φ.toContinuousLinearMap u = 0)
    (F : Framing (StableFraming.self _) c M P₀) :
    ∃ F' : Framing (StableFraming.self _) (c + 1)
        (ContinuousLinearMap.adjoint φ.toContinuousLinearMap ⁻¹' M ∩ {y | inner ℝ u y = 0})
        (P₀.map φ.toLinearMap ⊔ ℝ ∙ u),
      ∀ (x : ↥(ContinuousLinearMap.adjoint φ.toContinuousLinearMap ⁻¹' M ∩
          {y | inner ℝ u y = 0})) (t : unitInterval),
        (F'.toFun x t).toSubmodule =
          (F.toFun ⟨ContinuousLinearMap.adjoint φ.toContinuousLinearMap (x : E'), x.2.1⟩
            t).toSubmodule.map φ.toLinearMap ⊔ ℝ ∙ u :=
  ⟨F.hyperplane φ hu hφu rfl rfl rfl, fun x t =>
    Framing.hyperplane_toFun φ hu hφu rfl rfl rfl F x t⟩

/-! ### Walls -/

/-- A wall that a framed submanifold crosses transversely cuts it in a submanifold of one
dimension less.  Let `φ` be a linear functional and `x` a point of `M` at which `φ` does not
vanish on the tangent space of `M`.  Then the part of `M` in the wall through `x`, the level set
of `φ`, has a local equation with values in `ℝ^(c+1)` at `x`: the part of `M` on one side of the
wall is a submanifold with boundary, and its boundary is the part in the wall. -/
theorem exists_isLocalEquation_inter_wall (F : Framing (StableFraming.self _) c M P₀)
    (φ : E →L[ℝ] ℝ) {x : E}
    (hx : x ∈ M) {u : E} (hu : u ∈ tangentSpace M x) (hφu : φ u ≠ 0) :
    ∃ G : E → Fin (c + 1) → ℝ, IsLocalEquation (M ∩ {y | φ y = φ x}) x G := by
  obtain ⟨F₀, hF₀⟩ := F.exists_isLocalEquation x hx
  exact ⟨_, hF₀.inter_level φ (LinearMap.mem_ker.1 (tangentSpace_le_ker hF₀ hu)) hφu⟩

/-- Every horizontal line cuts the right half of the unit circle transversely, in a submanifold
of dimension zero: at each point `z` of the half circle the tangent vector `i z` is not
horizontal, so that the part of the half circle on the horizontal line through `z` has two local
equations at `z`.  The part of the half circle between two horizontal lines is thus an arc with
one end point on each line, a framed curve with boundary in the strip between the lines. -/
theorem exists_isLocalEquation_halfCircle_inter_horizontal {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) :
    ∃ G : ℂ → Fin 2 → ℝ,
      IsLocalEquation ((Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) ∩ {y | y.im = z.im}) z G := by
  obtain ⟨F⟩ := nonempty_halfCircle
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.1
  refine exists_isLocalEquation_inter_wall F Complex.imCLM hz (u := Complex.I * z) ?_ ?_
  · rw [tangentSpace_inter_of_isOpen hU hz.2, tangentSpace_circle hn,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [Complex.inner]
    ring
  · have : 0 < z.re := hz.2
    simpa using this.ne'

/-- An arc with boundary.  The right half of the unit circle is a framed curve that every
horizontal line `im z = a` with `|a| < 1` cuts transversely, in the one point
`(√(1 - a²), a)`, at which the part of the curve on the line has two local equations.  The part
of the half circle between two such lines is an arc with one end point on each of them: a framed
curve with boundary in the strip between the lines, transverse to its boundary. -/
theorem exists_framing_halfCircle_inter_horizontal :
    Nonempty (Framing (StableFraming.self _) 1 (Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re})
        (ℝ ∙ (1 : ℂ))) ∧
      ∀ a : ℝ, |a| < 1 →
        (Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) ∩ {y | y.im = a} = {⟨√(1 - a ^ 2), a⟩} ∧
        ∃ G : ℂ → Fin 2 → ℝ, IsLocalEquation
          ((Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) ∩ {y | y.im = a}) ⟨√(1 - a ^ 2), a⟩ G := by
  refine ⟨nonempty_halfCircle, fun a ha => ?_⟩
  have ha2 : 0 < 1 - a ^ 2 := by
    have := abs_lt.1 ha
    nlinarith
  have hs : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 ha2
  have hmem : (⟨√(1 - a ^ 2), a⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re} := by
    refine ⟨?_, hs⟩
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simp only
    rw [Real.sq_sqrt ha2.le]
    ring
  refine ⟨?_, ?_⟩
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨⟨hn, hre⟩, him⟩
      have h1 : y.re * y.re + y.im * y.im = 1 := by
        have := Complex.normSq_eq_norm_sq y
        rw [hn, Complex.normSq_apply] at this
        linarith
      apply Complex.ext
      · simp only
        rw [him] at h1
        have : y.re ^ 2 = 1 - a ^ 2 := by nlinarith
        rw [← this, Real.sqrt_sq hre.le]
      · exact him
    · rintro rfl
      exact ⟨⟨mem_sphere_zero_iff_norm.1 hmem.1, hs⟩, rfl⟩
  · exact exists_isLocalEquation_halfCircle_inter_horizontal hmem

/-- The part in a wall of a framed submanifold that crosses the wall transversely is a framed
submanifold of the wall.  Let `u` be a unit vector and `a` a real number such that at every point
of `M` in the wall `⟨u, x⟩ = a` some tangent vector of `M` is not orthogonal to `u`.  The cylinder
over the part of `M` in the wall, the set of the points whose orthogonal projection to the wall
lies in `M`, has a framing with the same codimension and base plane whose second half, at the
times `(1 + t) / 2`, is the framing of `M` at the projected points; its first half turns the
normal plane of the cylinder into that of `M`.  In this way the framing of a submanifold with
boundary restricts to its boundary. -/
theorem exists_cylinder_inter_wall (F : Framing (StableFraming.self _) c M P₀) {u : E}
    (hu : ‖u‖ = 1) (a : ℝ)
    (h : ∀ x ∈ M, inner ℝ u x = a → ∃ w ∈ tangentSpace M x, inner ℝ u w ≠ 0) :
    ∃ G : Framing (StableFraming.self _) c {y : E | y - (inner ℝ u y - a) • u ∈ M} P₀,
      ∀ (y : ↥{y : E | y - (inner ℝ u y - a) • u ∈ M}) (t : unitInterval),
        G.toFun y ⟨(1 + t) / 2, half_add_mem t⟩ =
          F.toFun ⟨(y : E) - (inner ℝ u (y : E) - a) • u, y.2⟩ t :=
  ⟨F.wallCylinder hu a h, F.wallCylinder_toFun hu a h⟩

/-- A curved example.  Every horizontal line cuts the right half of the unit circle
transversely, so that a framing of the half circle gives, for every real `a`, a framing of the
cylinder over the part of the half circle at height `a`, whose second half is the given framing
at the projected points.  For `|a| < 1` this cylinder is the vertical line through the point
`(√(1 - a²), a)` in which the line `im z = a` cuts the half circle. -/
theorem exists_cylinder_halfCircle_inter_horizontal {P₀ : Submodule ℝ ℂ}
    (F : Framing (StableFraming.self _) 1 (Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}) P₀) (a : ℝ) :
    (∃ G : Framing (StableFraming.self _) 1 {y : ℂ | y - (inner ℝ Complex.I y - a) • Complex.I ∈
          Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}} P₀,
        ∀ (y : ↥{y : ℂ | y - (inner ℝ Complex.I y - a) • Complex.I ∈
            Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}}) (t : unitInterval),
          G.toFun y ⟨(1 + t) / 2, half_add_mem t⟩ =
            F.toFun ⟨(y : ℂ) - (inner ℝ Complex.I (y : ℂ) - a) • Complex.I, y.2⟩ t) ∧
      (|a| < 1 → {y : ℂ | y - (inner ℝ Complex.I y - a) • Complex.I ∈
          Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re}} = {y : ℂ | y.re = √(1 - a ^ 2)}) := by
  refine ⟨exists_cylinder_inter_wall F (by simp) a fun x hx _ => ⟨Complex.I * x, ?_, ?_⟩,
    fun ha => ?_⟩
  · have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    rw [tangentSpace_inter_of_isOpen hU hx.2,
      tangentSpace_circle (mem_sphere_zero_iff_norm.1 hx.1),
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [Complex.inner]
    ring
  · have : 0 < x.re := hx.2
    simpa [Complex.inner] using this.ne'
  · have ha2 : 0 < 1 - a ^ 2 := by
      have := abs_lt.1 ha
      nlinarith
    ext y
    have hy : y - (inner ℝ Complex.I y - a) • Complex.I = ⟨y.re, a⟩ := by
      apply Complex.ext <;> simp [Complex.inner]
    simp only [Set.mem_ofPred_eq, hy, Set.mem_inter_iff, mem_sphere_zero_iff_norm]
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    constructor
    · rintro ⟨h1, h2⟩
      have : y.re ^ 2 = 1 - a ^ 2 := by linarith
      rw [← this, Real.sqrt_sq h2.le]
    · intro h
      have hs : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 ha2
      rw [h]
      exact ⟨by rw [Real.sq_sqrt ha2.le]; ring, hs⟩

/-- Transversality to the wall cannot be dropped.  A linear subspace `K` inside the wall
orthogonal to a unit vector `u` is framed in its codimension (`nonempty_submodule`), but the
cylinder over its part in the wall, which is the span of `K` and `u`, has one dimension too many:
it has no framing of the codimension of `K`, whatever the base plane. -/
theorem isEmpty_cylinder_of_le_wall (K : Submodule ℝ E) {u : E} (hu : ‖u‖ = 1)
    (hK : ∀ x ∈ K, inner ℝ u x = 0) (P₀ : Submodule ℝ E) :
    IsEmpty (Framing (StableFraming.self _) (finrank ℝ Kᗮ)
      {y : E | y - (inner ℝ u y - 0) • u ∈ K} P₀) := by
  refine ⟨fun G => ?_⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hset : {y : E | y - (inner ℝ u y - 0) • u ∈ K} = ((K ⊔ ℝ ∙ u : Submodule ℝ E) : Set E) := by
    ext y
    simp only [Set.mem_ofPred_eq, sub_zero, SetLike.mem_coe]
    constructor
    · intro hy
      have : y = (y - inner ℝ u y • u) + inner ℝ u y • u := by abel
      rw [this]
      exact Submodule.add_mem_sup hy (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    · intro hy
      obtain ⟨k, hk, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [inner_add_right, hK k hk, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      simpa using hk
  have h0 : (0 : E) ∈ {y : E | y - (inner ℝ u y - 0) • u ∈ K} := by simp
  have h1 := finrank_tangentSpace_add G ⟨0, h0⟩
  have h2 : tangentSpace {y : E | y - (inner ℝ u y - 0) • u ∈ K} (0 : E) = K ⊔ ℝ ∙ u := by
    rw [hset]
    exact tangentSpace_submodule _ (Submodule.zero_mem _)
  change finrank ℝ (tangentSpace {y : E | y - (inner ℝ u y - 0) • u ∈ K} (0 : E)) + _ = _ at h1
  rw [h2] at h1
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq K (ℝ ∙ u)
  have h4 : K ⊓ ℝ ∙ u = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxK, hxu⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hxu
    have := hK _ hxK
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hu] at this
    have hr : r = 0 := by simpa using this
    simp [hr]
  rw [h4, finrank_bot, finrank_span_singleton hu0] at h3
  have h5 := Submodule.finrank_add_finrank_orthogonal K
  omega

/-- Juxtaposition.  The union of two framed submanifolds of the same codimension and base plane,
neither of which meets the closure of the other, is framed; at each point its plane is that of
the framing of the part in which the point lies. -/
theorem exists_union {N : Set E} (F : Framing (StableFraming.self E) c M P₀)
    (G : Framing (StableFraming.self E) c N P₀) (hMN : ∀ x ∈ M, x ∉ closure N)
    (hNM : ∀ x ∈ N, x ∉ closure M) :
    ∃ K : Framing (StableFraming.self E) c (M ∪ N) P₀,
      (∀ (x : ↥(M ∪ N)) (h : (x : E) ∈ M) (t : unitInterval),
        K.toFun x t = F.toFun ⟨x, h⟩ t) ∧
      ∀ (x : ↥(M ∪ N)) (h : (x : E) ∈ N) (t : unitInterval), K.toFun x t = G.toFun ⟨x, h⟩ t := by
  classical
  refine ⟨F.union G hMN hNM, fun x h t => dif_pos h, fun x h t => ?_⟩
  have hx : (x : E) ∉ M := fun hM => hNM x h (subset_closure hM)
  exact dif_neg hx

/-- Rectilinear maps.  The image of a framed submanifold under a map `y ↦ a + r • y` with
`r ≠ 0`, a homothety followed by a translation, is framed, with the same codimension and base
plane. -/
theorem nonempty_image_rectilinear (F : Framing (StableFraming.self E) c M P₀) (a : E) {r : ℝ}
    (hr : r ≠ 0) :
    Nonempty (Framing (StableFraming.self E) c ((fun y => a + r • y) '' M) P₀) := by
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  let B : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)⁻¹
  have hA : ∀ y : E, A y = r • y := fun y => rfl
  have hB : ∀ y : E, B y = r⁻¹ • y := fun y => rfl
  have hAs : ∀ y : E, A.symm y = r⁻¹ • y := fun y => by
    rw [ContinuousLinearEquiv.symm_apply_eq, hA, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hAB : ∀ x y : E, inner ℝ (B x) (A y) = inner ℝ x y := fun x y => by
    rw [hA, hB, inner_smul_left, inner_smul_right, ← mul_assoc]
    simp [hr]
  have hP : P₀.map (B : E →ₗ[ℝ] E) = P₀ := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact P₀.smul_mem _ hv
    · intro hu
      refine ⟨r • u, P₀.smul_mem _ hu, ?_⟩
      change B (r • u) = u
      rw [hB, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have F1 : Framing (StableFraming.self E) c (A.symm ⁻¹' M) P₀ := F.mapEquiv A B hAB hP rfl
  refine ⟨F1.translate (-a) ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_preimage, hAs]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : r⁻¹ • (a + r • x + -a) = x := by
      rw [add_comm a, add_neg_cancel_right, smul_smul, inv_mul_cancel₀ hr, one_smul]
    rwa [this]
  · intro hy
    refine ⟨_, hy, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel

/-! ### Sets without framings -/

/-- The closed half-line has no framing of codimension `0`: it is not a submanifold of the line
at its end point. -/
theorem isEmpty_Ici : IsEmpty (Framing (StableFraming.self _) 0 (Set.Ici (0 : ℝ)) ⊥) :=
  ⟨fun F => not_exists_isLocalEquation_Ici (F.exists_isLocalEquation 0 Set.self_mem_Ici)⟩

/-- Local equations are smooth: at the origin the graph of `x ↦ x |x|`, which is cut out by a
continuously differentiable equation with onto derivative, has no transverse local equation. -/
theorem not_isLocalEquationAt_graph_mul_abs (G : ℝ × ℝ → Fin 1 → ℝ) :
    ¬ IsLocalEquationAt 𝓘(ℝ, ℝ × ℝ) {p : ℝ × ℝ | p.2 = p.1 * |p.1|} (0 : ℝ × ℝ) G := fun h =>
  not_isLocalEquation_graph_mul_abs G (isLocalEquationAt_self_iff.mp h)

/-- Smoothness is part of being a framed submanifold: the curve `y = x |x|` in the plane, which is
continuously differentiable and not twice, has no framing, whatever the base line. -/
theorem isEmpty_graph_mul_abs (P₀ : Submodule ℝ ℂ) :
    IsEmpty (Framing (StableFraming.self ℂ) 1 {z : ℂ | z.im = z.re * |z.re|} P₀) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨G, hG⟩ := F.isSubmanifold 0 (by simp)
  obtain ⟨hG, hsurj, U, hU, h0, heq⟩ := isLocalEquationAt_self_iff.mp hG
  set e := Complex.equivRealProdCLM
  refine not_isLocalEquation_graph_mul_abs (G ∘ e.symm)
    ⟨hG.comp e.symm.contDiff, ?_, e.symm ⁻¹' U, hU.preimage e.symm.continuous, by simpa using h0,
      ?_⟩
  · rw [fderiv_comp 0 (hG.differentiable (by simp) _) e.symm.differentiableAt,
      e.symm.fderiv, _root_.map_zero]
    exact hsurj.comp e.symm.surjective
  · ext p
    have := Set.ext_iff.mp heq (e.symm p)
    simpa [e] using this

/-- The unit circle of the plane has no framing for the framing of the plane by itself, whatever
the base line: its Gauss map winds twice around the circle of lines of the plane. -/
theorem isEmpty_circle (P₀ : Submodule ℝ ℂ) :
    IsEmpty (Framing (StableFraming.self _) 1 (Metric.sphere (0 : ℂ) 1) P₀) := by
  refine ⟨fun F => not_exists_homotopy_lineProj_sq
    ⟨fun p => (F.toFun p.1 p.2).1, (F.toFun ⟨1, by simp⟩ 1).1,
      continuous_subtype_val.comp F.continuous_toFun, fun p => (F.toFun p.1 p.2).2.1,
      fun z => ?_, fun z => congrArg Subtype.val (toFun_one_eq F z ⟨1, by simp⟩)⟩⟩
  have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  refine (ContinuousLinearMap.IsStarProjection.ext_iff (F.toFun z 0).2.1
    (StarProjection.isStarProjection_lineProj (by simp [hz]))).mpr ?_
  exact (F.map_zero_eq z).trans (orthogonal_tangentSpace_circle hz)

/-! ### Stabilised framings -/

section Stabilised

variable {E₀ W V : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [CompleteSpace E₀] [FiniteDimensional ℝ V] in
/-- For a constant framing of a vector space `E₀` stabilised by `W`, a linear isomorphism `e` of
`E₀ × W` with `V`, the Gauss plane of a subset at a point is the orthogonal complement in `V` of
the image under `e` of the tangent vectors of the subset paired with arbitrary vectors of `W`. -/
theorem gaussPlane_const [FiniteDimensional ℝ E₀] (e : (E₀ × W) ≃L[ℝ] V) (M : Set E₀) (x : E₀) :
    (StableFraming.const 𝓘(ℝ, E₀) e).gaussPlane M x =
      (((tangentSpace M x).prod ⊤).map (e : E₀ × W →ₗ[ℝ] V))ᗮ :=
  StableFraming.gaussPlane_const e M x

omit [CompleteSpace E₀] in
/-- The whole vector space is a framed submanifold of codimension `0` for every constant
framing, stabilised or not: its Gauss plane at every point is the zero plane. -/
theorem nonempty_univ_const (e : (E₀ × W) ≃L[ℝ] V) :
    Nonempty (Framing (StableFraming.const 𝓘(ℝ, E₀) e) 0 (Set.univ : Set E₀) ⊥) := by
  have : FiniteDimensional ℝ (E₀ × W) := e.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ E₀ :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ E₀ W) LinearMap.inl_injective
  have hbot : ((⊥ : Submodule ℝ V).starProjection).range = ⊥ :=
    Submodule.range_starProjection ⊥
  refine ⟨{ isSubmanifold := fun x _ => ⟨fun _ => 0, isLocalEquationAt_self_iff.mpr
              ⟨contDiff_const, fun y => ⟨0, Subsingleton.elim _ _⟩, Set.univ, isOpen_univ,
                Set.mem_univ x, by
                  ext y
                  simp⟩⟩
            toFun := fun _ _ => ⟨(⊥ : Submodule ℝ V).starProjection,
              isStarProjection_starProjection, by rw [hbot, finrank_bot]⟩
            continuous_toFun := continuous_const
            map_zero := fun x => ?_
            map_one := fun _ => hbot }⟩
  rw [StableFraming.gaussPlane_const, tangentSpace_eq_top_of_mem_nhds Filter.univ_mem]
  have htop : ((⊤ : Submodule ℝ E₀).prod (⊤ : Submodule ℝ W)).map (e : E₀ × W →ₗ[ℝ] V) = ⊤ := by
    rw [Submodule.prod_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  rw [htop, Submodule.top_orthogonal_eq_bot]
  exact hbot

-- Completeness of `E₀` is automatic: `e` makes `E₀` finite-dimensional.
set_option linter.unusedSectionVars false in
/-- A subset of a vector space of dimension `m` is framed for a constant `n`-framing exactly
when the cylinder over it, the set of the points of `V` whose component in `E₀` lies in the
subset, is framed in `V` framed by itself. -/
theorem nonempty_const_iff_cylinder (e : (E₀ × W) ≃L[ℝ] V) {c : ℕ} {M : Set E₀}
    {P₀ : Submodule ℝ V} :
    Nonempty (Framing (StableFraming.const 𝓘(ℝ, E₀) e) c M P₀) ↔
      Nonempty (Framing (StableFraming.self V) c {u : V | (e.symm u).1 ∈ M} P₀) := by
  have : FiniteDimensional ℝ (E₀ × W) := e.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ E₀ :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ E₀ W) LinearMap.inl_injective
  exact nonempty_framing_const_iff e

/-- The isomorphism of the plane stabilised by a line with `ℝ³` sends `(x + i y, s)` to
`(x, y, s)`. -/
theorem planeLineEquiv_apply (z : ℂ) (s : ℝ) :
    planeLineEquiv (z, s) = (!₂[z.re, z.im, s] : EuclideanSpace ℝ (Fin 3)) :=
  rfl

/-- The unit circle is a framed submanifold of the plane for the `3`-framing of the plane, the
framing stabilised by a line, with base line the added direction, although it has no framing for
the `2`-framing (`isEmpty_circle`). -/
theorem nonempty_circle_stable :
    Nonempty (Framing (StableFraming.const 𝓘(ℝ, ℂ) planeLineEquiv) 1 (Metric.sphere (0 : ℂ) 1)
      (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) :=
  ⟨circleStableFraming⟩

/-- The Gauss map of the unit circle for the `3`-framing of the plane: every framing starts, at
the point `z`, at the line through `(re z, im z, 0)`. -/
theorem toFun_zero_circle_stable {Q : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    (F : Framing (StableFraming.const 𝓘(ℝ, ℂ) planeLineEquiv) 1 (Metric.sphere (0 : ℂ) 1) Q)
    (z : Metric.sphere (0 : ℂ) 1) :
    (F.toFun z 0).toSubmodule =
      ℝ ∙ (!₂[(z : ℂ).re, (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) :=
  (F.map_zero z).trans (gaussPlane_circle_stable (mem_sphere_zero_iff_norm.1 z.2))

/-- A family of isomorphisms that jumps is not a framing: on the real line no framing is the
identity at the points `x ≤ 0` and minus the identity at the points `x > 0`. -/
theorem not_exists_stableFraming_sign :
    ¬ ∃ τ : StableFraming 𝓘(ℝ, ℝ) ℝ (Fin 0 → ℝ) ℝ,
      ∀ x v : ℝ, τ.equivAt x (v, 0) = if x ≤ 0 then v else -v := by
  rintro ⟨τ, hτ⟩
  have h1 : Continuous fun x : ℝ =>
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm (x, (1 : ℝ)), (0 : Fin 0 → ℝ)) :
        TangentBundle 𝓘(ℝ, ℝ) ℝ × (Fin 0 → ℝ)) :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).prodMk continuous_const
  have h2 : Continuous fun x : ℝ => if x ≤ 0 then (1 : ℝ) else -1 := by
    have h3 := τ.2.1.comp h1
    refine h3.congr fun x => ?_
    exact hτ x 1
  have h4 := (h2.tendsto 0).eventually (lt_mem_nhds (show (0 : ℝ) < if (0 : ℝ) ≤ 0 then (1 : ℝ)
    else -1 by simp))
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.mp h4
  have h6 := h5 (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith)
  rw [if_neg (by linarith)] at h6
  linarith

end Stabilised

/-! ### The local equations, the tangent space and the framing of the ambient manifold -/

section Equation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
  [ChartedSpace H X] {M₀ : Set X} {x : X} {c : ℕ} {F : E → Fin c → ℝ}

/-- The tangent space does not depend on the choice of a local equation: at a point of the
subset, a boundary point or a corner of the manifold included, it is the kernel of the derivative
of any one transverse local equation. -/
theorem tangentSpaceAt_eq_ker (hx : x ∈ M₀) (hF : IsLocalEquationAt I M₀ x F) :
    tangentSpaceAt I M₀ x =
      LinearMap.ker (fderiv ℝ F (extChartAt I x x) : E →ₗ[ℝ] Fin c → ℝ) :=
  HigherTangle.tangentSpaceAt_eq_ker hx hF

omit [CompleteSpace E] in
/-- The codimension is well defined: two transverse local equations of a subset at one of its
points have the same number of components. -/
theorem eq_of_isLocalEquationAt [FiniteDimensional ℝ E] (hx : x ∈ M₀) {c' : ℕ}
    {G : E → Fin c' → ℝ} (hF : IsLocalEquationAt I M₀ x F) (hG : IsLocalEquationAt I M₀ x G) :
    c = c' := by
  have h1 := HigherTangle.finrank_tangentSpaceAt_add hx hF
  have h2 := HigherTangle.finrank_tangentSpaceAt_add hx hG
  omega

variable [IsManifold I ∞ X] {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Where the subset has a transverse local equation with values in `ℝ^c`, its Gauss plane has
dimension `c`, for every framing of the manifold. -/
theorem finrank_gaussPlane_of_isLocalEquationAt [FiniteDimensional ℝ V]
    (τ : StableFraming I X W V) (hx : x ∈ M₀) (hF : IsLocalEquationAt I M₀ x F) :
    finrank ℝ (τ.gaussPlane M₀ x) = c :=
  τ.finrank_gaussPlane hx hF

/-- A framed manifold, with or without boundary and corners, is a framed submanifold of itself
of codimension `0`, and its Gauss plane at every point is the zero plane. -/
theorem nonempty_univ [FiniteDimensional ℝ V] (τ : StableFraming I X W V) :
    Nonempty (Framing τ 0 (Set.univ : Set X) ⊥) ∧ ∀ x : X, τ.gaussPlane Set.univ x = ⊥ :=
  ⟨⟨Framing.univ τ⟩, τ.gaussPlane_univ⟩

omit [CompleteSpace E] in
/-- The framings are the trivialisations of the stabilised tangent bundle: a framing `τ`
corresponds to the homeomorphism `(x, y) ↦ (x, τ_x y)` of the total space of the direct sum of
the tangent bundle and the trivial bundle with fibre `W` with the product `X × V`, and every
homeomorphism of these spaces over `X` that is linear on the fibres comes from exactly one
framing. -/
theorem exists_equiv_trivialization :
    ∃ Φ : StableFraming I X W V ≃
        {φ : TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) ≃ₜ X × V //
          (∀ p, (φ p).1 = p.1) ∧
            ∀ x : X, IsLinearMap ℝ fun y : TangentSpace I x × W => (φ ⟨x, y⟩).2},
      ∀ (τ : StableFraming I X W V)
        (p : TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W)),
        (Φ τ).1 p = (p.1, τ.equivAt p.1 p.2) :=
  ⟨StableFraming.equivHomeomorph, fun τ p => τ.toHomeomorph_apply p⟩

end Equation

section Point

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {W V : Type} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A point of a framed manifold without boundary, of dimension `m`, is a framed submanifold of
codimension `m`, with base plane its Gauss plane: the orthogonal complement of the image under
the framing at the point of the stabilising space.  Such is the origin of the disk of `ℝ^(n-k)`
with its `n`-framing, a `k`-framed submanifold with Gauss plane of dimension `n - k`. -/
theorem nonempty_singleton (τ : StableFraming I X W V) (x : X) :
    Nonempty (Framing τ (finrank ℝ E) ({x} : Set X)
      (((⊥ : Submodule ℝ (TangentSpace I x)).prod (⊤ : Submodule ℝ W)).map
        (τ.equivAt x : TangentSpace I x × W →ₗ[ℝ] V))ᗮ) := by
  rw [← τ.gaussPlane_singleton x]
  exact ⟨Framing.singleton τ x rfl⟩

end Point

/-! ### Manifolds with boundary and with corners -/

section Boundary

open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n]

/-- In the half-space `{y ∈ ℝⁿ | 0 ≤ y 0}` framed by `ℝⁿ` itself, the hyperplane `y j = 0`, for
`j ≠ 0`, which crosses the boundary transversely, is a framed submanifold of codimension `1` with
base line the `j`-th axis. -/
theorem nonempty_halfSpace_hyperplane {j : Fin n} (hj : j ≠ 0) :
    Nonempty (Framing (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) 1
      {y : EuclideanHalfSpace n | y.1 j = 0}
      (ℝ ∙ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)))) :=
  ⟨halfSpaceHyperplaneFraming hj⟩

/-- Every framing of the hyperplane `y j = 0` of the half-space starts at the `j`-th axis, at
the points of the boundary as at the interior points. -/
theorem toFun_zero_halfSpace_hyperplane {j : Fin n} (hj : j ≠ 0)
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (F : Framing (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) 1
      {y : EuclideanHalfSpace n | y.1 j = 0} Q)
    (x : {y : EuclideanHalfSpace n | y.1 j = 0}) :
    (F.toFun x 0).toSubmodule =
      ℝ ∙ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) :=
  (F.map_zero x).trans (gaussPlane_halfSpace_hyperplane hj x x.2)

/-- A hyperplane that crosses the boundary of the half-space at any angle is there too the zero set
of its linear equation. -/
theorem isLocalEquationAt_halfSpace_slanted {a : EuclideanSpace ℝ (Fin n)} {k : Fin n} (hk : k ≠ 0)
    (ha : a k ≠ 0) (x : EuclideanHalfSpace n) :
    IsLocalEquationAt (𝓡∂ n) {y : EuclideanHalfSpace n | ⟪a, y.1⟫ = 0} x
      (ContinuousLinearMap.pi fun _ : Fin 1 => innerSL ℝ a) := by
  have hcone (s : ℝ) : s • EuclideanSpace.single k (1 : ℝ) ∈
      posTangentConeAt (Set.range (𝓡∂ n)) (extChartAt (𝓡∂ n) x x) := by
    rw [range_modelWithCornersEuclideanHalfSpace, extChartAt_halfSpace_apply]
    refine mem_posTangentConeAt_of_segment_subset
      ((EuclideanHalfSpace.convex (n := n)).segment_subset x.2 ?_)
    show 0 ≤ (x.1 + s • EuclideanSpace.single k (1 : ℝ)) 0
    simpa [hk.symm] using x.2
  refine ⟨ContinuousLinearMap.contDiff _, fun w => ⟨_, hcone (w 0 / a k), ?_, ?_⟩, Set.univ,
    isOpen_univ, Set.mem_univ _, ?_⟩
  · rw [← neg_smul]
    exact hcone _
  · rw [ContinuousLinearMap.fderiv]
    ext i
    rw [Subsingleton.elim i 0]
    simp [EuclideanSpace.inner_single_right, ha]
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, and_congr_left_iff]
    intro h
    rw [extChartAt_halfSpace_target] at h
    rw [Set.mem_preimage, Set.mem_ofPred_eq, extChartAt_halfSpace_symm_apply x h]
    simp [funext_iff]

/-- **A hyperplane that crosses the boundary of the half-space at any angle** is a framed
submanifold with constant Gauss map: no right angle is asked for at the boundary. -/
theorem nonempty_halfSpace_slanted {a : EuclideanSpace ℝ (Fin n)} {k : Fin n} (hk : k ≠ 0)
    (ha : a k ≠ 0) :
    Nonempty (Framing (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) 1
      {y : EuclideanHalfSpace n | ⟪a, y.1⟫ = 0} (ℝ ∙ a)) := by
  have h0 : a ≠ 0 := fun h => ha (by simp [h])
  refine ⟨⟨fun x _ => ⟨_, isLocalEquationAt_halfSpace_slanted hk ha x⟩,
    fun _ _ => RealGrassmannian.ofSubmodule _ (finrank_span_singleton h0), continuous_const,
    fun x => ?_, fun _ => RealGrassmannian.toSubmodule_ofSubmodule _ _⟩⟩
  rw [RealGrassmannian.toSubmodule_ofSubmodule, StableFraming.gaussPlane,
    HigherTangle.tangentSpaceAt_eq_ker x.2 (isLocalEquationAt_halfSpace_slanted hk ha x.1),
    ContinuousLinearMap.fderiv, ← Submodule.orthogonal_orthogonal (ℝ ∙ a)]
  congr 1
  ext v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · exact fun hv => ⟨(v, 0), ⟨funext fun _ => hv, Submodule.mem_top⟩, rfl⟩
  · rintro ⟨⟨u, w⟩, ⟨hu, -⟩, rfl⟩
    exact congrFun hu 0

/-- The boundary `y 0 = 0` of the half-space is not transverse to itself: at none of its points
has it a transverse local equation with values in a space of positive dimension. -/
theorem not_isLocalEquationAt_halfSpace_boundary (x : EuclideanHalfSpace n) (hx : x.1 0 = 0)
    {c : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin (c + 1) → ℝ) :
    ¬ IsLocalEquationAt (𝓡∂ n) {y : EuclideanHalfSpace n | y.1 0 = 0} x F :=
  HigherTangle.not_isLocalEquationAt_halfSpace_boundary x hx F

/-- The boundary of the half-space has no framing of positive codimension, whatever the base
plane: a framed submanifold meets the boundary transversely. -/
theorem isEmpty_halfSpace_boundary (c : ℕ) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsEmpty (Framing (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) (c + 1)
      {y : EuclideanHalfSpace n | y.1 0 = 0} P₀) := by
  refine ⟨fun F => ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} := by simp
  obtain ⟨G, hG⟩ := F.isSubmanifold ⟨0, h0⟩ rfl
  exact HigherTangle.not_isLocalEquationAt_halfSpace_boundary ⟨0, h0⟩ rfl G hG

/-- A framed submanifold of a manifold with boundary restricts to the boundary.  Let `M₀` be a
framed submanifold of codimension `c` of the half-space `{y ∈ ℝⁿ | 0 ≤ y 0}`.  The cylinder over
the part of `M₀` in the boundary, the set of the points of `ℝⁿ` whose coordinates other than
`y 0` are those of a boundary point of `M₀`, is a framed submanifold of `ℝⁿ` of the same
codimension and base plane, and in the second half of the time its framing is the given one at
that boundary point.  By `nonempty_const_iff_cylinder` the cylinder is framed exactly when the
boundary of `M₀` is, in the boundary hyperplane with its `n`-framing: in this way a framed
submanifold of `V × [0, 1]` gives framed submanifolds of the faces `V × {i}`. -/
theorem exists_boundaryCylinder {c : ℕ} {M₀ : Set (EuclideanHalfSpace n)}
    {P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀) :
    ∃ G : Framing (StableFraming.self (EuclideanSpace ℝ (Fin n))) c
        {y : EuclideanSpace ℝ (Fin n) | ∃ x ∈ M₀, x.1 0 = 0 ∧ ∀ j, j ≠ 0 → x.1 j = y j} P₀,
      ∀ (y : ↥{y : EuclideanSpace ℝ (Fin n) | ∃ x ∈ M₀, x.1 0 = 0 ∧ ∀ j, j ≠ 0 → x.1 j = y j})
        (x : M₀), x.1.1 0 = 0 → (∀ j, j ≠ 0 → x.1.1 j = y.1 j) → ∀ t : unitInterval,
        G.toFun y ⟨(1 + t) / 2, half_add_mem t⟩ = F.toFun x t :=
  F.exists_boundaryCylinder

end Boundary

section Corners

/-- A framed submanifold through a corner.  The product `[0, ∞)^j × ℝ^c` has the framing by the
identity, with values in the Euclidean product `ℝ^j × ℝ^c`, and for it every slice
`[0, ∞)^j × {b}`, which contains the corner point `(0, b)`, is a framed submanifold of
codimension `c`, whose Gauss plane at every point is the second factor `0 × ℝ^c`. -/
theorem exists_quadrant_slice (j c : ℕ) :
    ∃ τ : StableFraming ((modelWithCornersEuclideanQuadrant j).prod (𝓡 c))
        (EuclideanQuadrant j × EuclideanSpace ℝ (Fin c)) ((Fin 0 → ℝ) × (Fin 0 → ℝ))
        (WithLp 2 (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin c))),
      (∀ (z : EuclideanQuadrant j × EuclideanSpace ℝ (Fin c))
          (v : TangentSpace ((modelWithCornersEuclideanQuadrant j).prod (𝓡 c)) z)
          (w : (Fin 0 → ℝ) × (Fin 0 → ℝ)), τ.equivAt z (v, w) = WithLp.toLp 2 (v.1, v.2)) ∧
        ∀ b : EuclideanSpace ℝ (Fin c),
          ∃ P₀ : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin c))),
            Nonempty (Framing τ c
              {p : EuclideanQuadrant j × EuclideanSpace ℝ (Fin c) | p.2 = b} P₀) ∧
              ∀ (a : EuclideanQuadrant j)
                (u : WithLp 2 (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin c))),
                u ∈ τ.gaussPlane {p : EuclideanQuadrant j × EuclideanSpace ℝ (Fin c) | p.2 = b}
                  (a, b) ↔ u.fst = 0 :=
  ⟨StableFraming.quadrantProd j c, StableFraming.quadrantProd_apply j c, fun b =>
    ⟨_, ⟨quadrantSliceFraming j c b⟩, fun a u => gaussPlane_quadrant_slice j c a b u⟩⟩

/-- Nothing of positive codimension is transverse to the corner of the quadrant `[0, ∞)ⁿ`: no
subset has at the corner point a transverse local equation with values in a space of positive
dimension. -/
theorem not_isLocalEquationAt_quadrant_corner {n : ℕ} (M₀ : Set (EuclideanQuadrant n)) {c : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin (c + 1) → ℝ) :
    ¬ IsLocalEquationAt (modelWithCornersEuclideanQuadrant n) M₀ (0 : EuclideanQuadrant n) F :=
  HigherTangle.not_isLocalEquationAt_quadrant_corner M₀ F

/-- A subset of the quadrant through the corner point, such as the diagonal of the quarter
plane, has no framing of positive codimension. -/
theorem isEmpty_quadrant_of_corner_mem {n : ℕ} {M₀ : Set (EuclideanQuadrant n)}
    (h0 : (0 : EuclideanQuadrant n) ∈ M₀) (c : ℕ)
    (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsEmpty (Framing (StableFraming.const (modelWithCornersEuclideanQuadrant n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) (c + 1)
      M₀ P₀) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨G, hG⟩ := F.isSubmanifold 0 h0
  exact HigherTangle.not_isLocalEquationAt_quadrant_corner M₀ G hG

end Corners

/-! ### Framed manifolds that are not vector spaces -/

section Curved

/-- A point of the sphere, stably framed.  The unit sphere of `ℝ^(n+1)`, a manifold of dimension
`n`, has the `(n+1)`-framing `(v, s) ↦ v + s z` at the point `z`, the tangent vector `v` being
taken in `ℝ^(n+1)` by the derivative of the inclusion.  For it the Gauss plane of the point `z`
is the hyperplane orthogonal to `z`, and the point is a framed submanifold of codimension `n`. -/
theorem exists_sphere_singleton (n : ℕ) :
    ∃ τ : StableFraming (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ℝ
        (EuclideanSpace ℝ (Fin (n + 1))),
      (∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v : TangentSpace (𝓡 n) z)
          (s : ℝ), τ.equivAt z (v, s) =
            mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
              EuclideanSpace ℝ (Fin (n + 1))) z v + s • (z : EuclideanSpace ℝ (Fin (n + 1)))) ∧
        ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          τ.gaussPlane ({z} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) z =
              (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ ∧
            Nonempty (Framing τ n
              ({z} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
              (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) := by
  refine ⟨StableFraming.sphere n, fun z v s => StableFraming.sphere_apply z v s, fun z => ?_⟩
  have h := gaussPlane_sphere_singleton z
  refine ⟨h, ?_⟩
  rw [← h]
  exact ⟨Framing.singleton _ z finrank_euclideanSpace_fin⟩

/-- A framed circle in a framed torus.  The torus, the product of two unit circles of the plane,
has a `2`-framing for which every circle `S¹ × {b}` is a framed submanifold of codimension `1`,
whose Gauss plane at every point is the second axis of `ℝ × ℝ`. -/
theorem exists_torus_circle :
    ∃ τ : StableFraming ((𝓡 1).prod (𝓡 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ((Fin 0 → ℝ) × (Fin 0 → ℝ)) (WithLp 2 (ℝ × ℝ)),
      ∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ P₀ : Submodule ℝ (WithLp 2 (ℝ × ℝ)),
          Nonempty (Framing τ 1
            {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.2 = b} P₀) ∧
            ∀ (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (u : WithLp 2 (ℝ × ℝ)),
              u ∈ τ.gaussPlane
                {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
                  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.2 = b} (a, b) ↔
                u.fst = 0 :=
  ⟨StableFraming.torus, fun b => ⟨_, ⟨torusCircleFraming b⟩, fun a u =>
    gaussPlane_torus_circle a b u⟩⟩

/-- The framing of the ambient manifold matters.  The punctured plane, the manifold of the
non-zero complex numbers, has the framing `v ↦ v z⁻¹` at the point `z`, and for it the unit
circle is a framed submanifold of codimension `1`: its Gauss plane is the real axis at every
point. -/
theorem exists_puncturedPlane_circle :
    ∃ τ : StableFraming 𝓘(ℝ, ℂ) ℂˣ (Fin 0 → ℝ) ℂ,
      (∀ (z : ℂˣ) (v : ℂ) (w : Fin 0 → ℝ), τ.equivAt z (v, w) = v * ((z⁻¹ : ℂˣ) : ℂ)) ∧
        (∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
          τ.gaussPlane (Units.val ⁻¹' Metric.sphere (0 : ℂ) 1) z = ℝ ∙ (1 : ℂ)) ∧
        Nonempty (Framing τ 1 (Units.val ⁻¹' Metric.sphere (0 : ℂ) 1) (ℝ ∙ (1 : ℂ))) :=
  ⟨StableFraming.unitsInv, fun z v w => StableFraming.unitsMul_apply _ _ z v w,
    fun _ hz => StableFraming.gaussPlane_unitsInv_circle hz, nonempty_framing_unitsInv_circle⟩

/-- For the framing of the punctured plane by the identity at every point, the unit circle has no
framing, whatever the base line, as in the whole plane. -/
theorem isEmpty_puncturedPlane_circle (τ : StableFraming 𝓘(ℝ, ℂ) ℂˣ (Fin 0 → ℝ) ℂ)
    (hτ : ∀ (z : ℂˣ) (v : ℂ) (w : Fin 0 → ℝ), τ.equivAt z (v, w) = v) (P₀ : Submodule ℝ ℂ) :
    IsEmpty (Framing τ 1 (Units.val ⁻¹' Metric.sphere (0 : ℂ) 1) P₀) := by
  have h : τ = StableFraming.unitsFlat := by
    refine Subtype.ext (funext fun z => ContinuousLinearEquiv.ext (funext fun y => ?_))
    obtain ⟨v, w⟩ := y
    have h1 : StableFraming.unitsFlat.1 z (v, w) = (show ℂ from v) * ((1 : ℂˣ) : ℂ) :=
      StableFraming.unitsMul_apply _ _ z v w
    rw [Units.val_one, mul_one] at h1
    exact (hτ z v w).trans h1.symm
  rw [h]
  exact isEmpty_framing_unitsFlat_circle P₀

/-- The real axis of the plane is a framed submanifold of codimension `1` for every framing of
the plane, with base line its Gauss line at the origin: the Gauss map is continuous, because the
framing is, and the line contracts to the origin. -/
theorem nonempty_realAxis (τ : StableFraming 𝓘(ℝ, ℂ) ℂ (Fin 0 → ℝ) ℂ) :
    Nonempty (Framing τ 1 {z : ℂ | z.im = 0} (τ.gaussPlane {z : ℂ | z.im = 0} 0)) :=
  nonempty_framing_realAxis τ

end Curved

end Sanity

end Framing

end HigherTangle

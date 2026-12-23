/-
The state sums of quantum hyperbolic invariants.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.QuantumHyperbolic.MatrixDilogarithm
import Canon.Lemmas.Knot.Stereographic
import Canon.TopManifold.ROrientation
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.LocalMap

/-!
# The quantum hyperbolic state sum

A charged D-triangulation of an oriented triple `(W, L, ρ)` gives every tetrahedron the sign of
its branching, the three cross-ratio numerators of its idealization with their `N`-th roots, and
so the entries of a symmetrised quantum dilogarithm, one index in `ℤ / N` for each face.  The
state sum contracts them and divides by `N` to the number of vertices.

## Main definitions

* `QuantumHyperbolic.IsPositive T μ t`: the branching orients the tetrahedron `t` as `μ`.
* `QuantumHyperbolic.numerator T t`: the numerators `p₀, p₁, p₂` of the idealization.
* `QuantumHyperbolic.numeratorRoot T N t`: their common `N`-th roots.
* `T.chargedTetrahedron μ t`: the charged `I`-tetrahedron of `t`.
* `QuantumHyperbolic.stateSum T N μ`: the normalised state sum `H_N`.
* `QuantumHyperbolic.IsOrientationPreserving μ μ' f`: the homeomorphism `f` carries `μ` to `μ'`.
* `QuantumHyperbolic.IsOutwardFirstOrientation μ`: `μ` orients `S³` as the boundary of the ball.
-/

noncomputable section

open scoped Classical
open TuraevViro AlgebraicTopology Set

namespace QuantumHyperbolic

universe u

variable {W : Type u} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)

/-- The vertex `v k` of the tetrahedron `t` in the order given by the branching. -/
def DTriangulation.vertex (t : T.tri.Tet) (k : Fin 4) : Fin 4 :=
  (T.rank t).symm k

/-- The edge of the tetrahedron `t` between the vertices `v j` and `v k` of the branching. -/
def DTriangulation.orderedEdge (t : T.tri.Tet) (j k : Fin 4) (h : j ≠ k) : TetEdge :=
  ⟨{T.vertex t j, T.vertex t k}, Finset.card_pair ((T.rank t).symm.injective.ne h)⟩

/-- The tetrahedron `t` as a singular simplex of `W`, with its vertices in the order of the
branching. -/
def DTriangulation.simplex (t : T.tri.Tet) : C(stdSimplex ℝ (Fin 4), W) where
  toFun x := point T.tri T.not_ideal t (stdSimplex.map (T.vertex t) x)
  continuous_toFun := (continuous_point T.tri T.not_ideal t).comp (stdSimplex.continuous_map _)

/-- The branching orients the tetrahedron `t` as `μ`: at the image of the barycentre, the class
of the simplex with its vertices in the order of the branching is the local orientation.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.11
Convention: `W` is a closed 3-manifold in the source, where exactly one of the two orientations agrees. -/
def IsPositive (μ : TopManifold.ROrientation ℤ 3 W) (t : T.tri.Tet) : Prop :=
  relativeHomology.ofSimplex ℤ (univ : Set W) ({T.simplex t stdSimplex.barycenter}ᶜ : Set W)
      (subset_univ _) 3 (T.simplex t) = (μ.toFun (T.simplex t stdSimplex.barycenter)).val

/-- The image of the point `0` of `ℙ¹ = ℂ ∪ {∞}` by a Moebius transformation, where it is not
`∞`: the element `x ↦ (a x + b) / (c x + d)` sends it to `b / d`, which does not depend on the
lift.  The value is `0` where the image is `∞`. -/
def imageOfZero (g : PSL2) : ℂ :=
  moveVec g ![0, 1] 0 / moveVec g ![0, 1] 1

/-- The point `u k` of the idealization of the tetrahedron `t`: the image of `0` by the value on
the edge from `v 0` to `v k`. -/
def DTriangulation.idealPoint (t : T.tri.Tet) (k : Fin 4) : ℂ :=
  imageOfZero (T.z t (T.vertex t 0) (T.vertex t k))

/-- The point `u 0` is `0`, the value on the edge from `v 0` to itself being `1`. -/
theorem DTriangulation.idealPoint_zero (t : T.tri.Tet) : T.idealPoint t 0 = 0 := by
  have h : T.z t (T.vertex t 0) (T.vertex t 0) = 1 :=
    mul_eq_left.1 (T.isCocycle.1 t (T.vertex t 0) (T.vertex t 0) (T.vertex t 0))
  obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℂ)) 1
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 g.2
  have h0 : moveVec 1 ![0, 1] 0 = 0 := by
    simp only [moveVec, show ((1 : PSL2).out : Matrix.SpecialLinearGroup (Fin 2) ℂ) = 1 * g from hg,
      one_mul, ← hr]
    simp
  rw [DTriangulation.idealPoint, imageOfZero, h, h0, zero_div]

/-- The numerators `p₀ = u₁ (u₃ - u₂)`, `p₁ = (u₂ - u₁) u₃`, `p₂ = -u₂ (u₃ - u₁)` of the
idealization of a tetrahedron with the points `0, u₁, u₂, u₃` of `ℂ`, so that its moduli are
`w i = -p (i+1) / p (i+2)`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.13 -/
def numerator (t : T.tri.Tet) : Fin 3 → ℂ :=
  ![T.idealPoint t 1 * (T.idealPoint t 3 - T.idealPoint t 2),
    (T.idealPoint t 2 - T.idealPoint t 1) * T.idealPoint t 3,
    -(T.idealPoint t 2 * (T.idealPoint t 3 - T.idealPoint t 1))]

/-- The three numerators have sum zero. -/
theorem numerator_sum_eq_zero (t : T.tri.Tet) :
    numerator T t 0 + numerator T t 1 + numerator T t 2 = 0 := by
  simp [numerator]
  ring

/-- No numerator is zero, the four points being distinct. -/
theorem numerator_apply_ne_zero (t : T.tri.Tet) (i : Fin 3) : numerator T t i ≠ 0 := by
  have hd : ∀ j k, j ≠ k → T.idealPoint t j ≠ T.idealPoint t k := fun j k hjk h => by
    rw [DTriangulation.idealPoint, DTriangulation.idealPoint, imageOfZero, imageOfZero] at h
    exact T.full t j k hjk
      (sub_eq_zero.2 (((div_eq_div_iff (T.ne_infty t j) (T.ne_infty t k)).1 h).trans (mul_comm _ _)))
  have h0 : ∀ j, j ≠ 0 → T.idealPoint t j ≠ 0 := fun j hj =>
    T.idealPoint_zero t ▸ hd j 0 hj
  fin_cases i <;> simp [numerator, sub_eq_zero, hd, h0]

/-- The determinant of the vectors to which the lifts of the values on the edges from the first
vertex move `(0, 1)`, for two of the four points of the idealization of the tetrahedron `t`. -/
def DTriangulation.bracket (t : T.tri.Tet) (j k : Fin 4) : ℂ :=
  det2 (moveVec (T.z t (T.vertex t 0) (T.vertex t j)) ![0, 1])
    (moveVec (T.z t (T.vertex t 0) (T.vertex t k)) ![0, 1])

/-- The product of the denominators of the four points in these coordinates. -/
def DTriangulation.denominator (t : T.tri.Tet) : ℂ :=
  ∏ k, moveVec (T.z t (T.vertex t 0) (T.vertex t k)) ![0, 1] 1

variable (N : ℕ)

/-- An `N`-th root of a number `p`, taken, where `p = ± b c` and `N` is odd, from the roots of
the two factors: `± (b²) ^ (1 / 2N) (c²) ^ (1 / 2N)`; the principal root where neither sign
gives one. -/
def rootOfFactors (p b c : ℂ) : ℂ :=
  let r := (b ^ 2) ^ ((1 : ℂ) / (2 * N)) * (c ^ 2) ^ ((1 : ℂ) / (2 * N))
  if r ^ N = p then r else if (-r) ^ N = p then -r else p ^ (N : ℂ)⁻¹

/-- The `N`-th roots `p' i` of the numerators, chosen in common for the whole triangulation: a
numerator times the product `D` of the denominators is up to sign the product of the brackets of
two opposite edges, whose squares do not depend on the tetrahedron; each edge takes the principal
`2N`-th root of its squared bracket, and the three roots are divided by one `N`-th root of `D`. -/
def numeratorRoot (t : T.tri.Tet) : Fin 3 → ℂ := fun i =>
  rootOfFactors N (numerator T t i * T.denominator t)
      (![T.bracket t 0 1, T.bracket t 1 2, T.bracket t 0 2] i)
      (![T.bracket t 2 3, T.bracket t 0 3, T.bracket t 1 3] i) /
    T.denominator t ^ (N : ℂ)⁻¹

/-- They are roots of the numerators. -/
theorem numeratorRoot_pow_eq [NeZero N] (t : T.tri.Tet) (i : Fin 3) :
    numeratorRoot T N t i ^ N = numerator T t i := by
  have hD : T.denominator t ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => T.ne_infty t k
  have key : ∀ p b c : ℂ, rootOfFactors N p b c ^ N = p := fun p b c => by
    simp only [rootOfFactors]
    split_ifs with h h'
    exacts [h, h', Complex.cpow_nat_inv_pow _ (NeZero.ne N)]
  rw [numeratorRoot, div_pow, key, Complex.cpow_nat_inv_pow _ (NeZero.ne N),
    mul_div_cancel_right₀ _ hD]

/-- The three charges of a tetrahedron at the edges `v₀v₁`, `v₁v₂`, `v₀v₂` have sum one. -/
theorem DTriangulation.charge_orderedEdge_sum (t : T.tri.Tet) :
    T.charge t (T.orderedEdge t 0 1 (by decide)) + T.charge t (T.orderedEdge t 1 2 (by decide)) +
      T.charge t (T.orderedEdge t 0 2 (by decide)) = 1 := by
  have h := T.isIntegralCharge.2.1 t (T.vertex t 0)
  have hmem : ∀ σ : Equiv.Perm (Fin 4),
      (Finset.univ.filter fun s : TetEdge => σ 0 ∈ s.1) =
        {⟨{σ 0, σ 1}, Finset.card_pair (σ.injective.ne (by decide))⟩,
          ⟨{σ 0, σ 2}, Finset.card_pair (σ.injective.ne (by decide))⟩,
          ⟨{σ 0, σ 3}, Finset.card_pair (σ.injective.ne (by decide))⟩} ∧
      Disjoint ({σ 0, σ 3} : Finset (Fin 4)) {σ 1, σ 2} := by
    decide
  have hm := hmem (T.rank t).symm
  have h3 : T.charge t (T.orderedEdge t 0 3 (by decide)) =
      T.charge t (T.orderedEdge t 1 2 (by decide)) := T.isIntegralCharge.1 t _ _ hm.2
  have hne : ∀ j k : Fin 4, ∀ hj : (0 : Fin 4) ≠ j, ∀ hk : (0 : Fin 4) ≠ k, j ≠ k →
      T.orderedEdge t 0 j hj ≠ T.orderedEdge t 0 k hk := fun j k hj hk hjk h => by
    have e : T.vertex t j ∈ ({T.vertex t 0, T.vertex t k} : Finset (Fin 4)) := by
      have e' : ({T.vertex t 0, T.vertex t j} : Finset (Fin 4)) = {T.vertex t 0, T.vertex t k} :=
        congrArg Subtype.val h
      exact e' ▸ Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self _))
    simp [DTriangulation.vertex, hj.symm, hjk] at e
  rw [show (Finset.univ.filter fun s : TetEdge => T.vertex t 0 ∈ s.1) =
      {T.orderedEdge t 0 1 (by decide), T.orderedEdge t 0 2 (by decide),
        T.orderedEdge t 0 3 (by decide)} from hm.1,
    Finset.sum_insert (by simp [hne 1 2, hne 1 3]), Finset.sum_pair (hne 2 3 _ _ (by decide)),
    h3] at h
  linarith

/-- The modular triple `w j = -p (j+1) / p (j+2)` of the idealization of the tetrahedron `t`. -/
def DTriangulation.modulus (t : T.tri.Tet) (j : Fin 3) : ℂ :=
  -numerator T t (j + 1) / numerator T t (j + 2)

/-- The tetrahedron `t` as a charged `I`-tetrahedron for the orientation `μ`: oriented so that its
index is that of the branching, with the modular triple of its idealization and its charge. -/
def DTriangulation.chargedTetrahedron (μ : TopManifold.ROrientation ℤ 3 W)
    (t : T.tri.Tet) : ChargedTetrahedron where
  orientation := (if IsPositive T μ t then 1 else -1) * Equiv.Perm.sign (T.rank t)
  rank := T.rank t
  modulus := T.modulus t
  modulus_ne_zero j := div_ne_zero (neg_ne_zero.2 (numerator_apply_ne_zero T t _))
    (numerator_apply_ne_zero T t _)
  modulus_succ j := by
    have hs := numerator_sum_eq_zero T t
    have hn := numerator_apply_ne_zero T t
    simp only [DTriangulation.modulus, neg_div, sub_neg_eq_add]
    rw [one_add_div (hn _), one_div_div]
    have : ∀ j : Fin 3, numerator T t (j + 2) + numerator T t (j + 1) = -numerator T t j := by
      intro j
      fin_cases j <;> simp <;> linear_combination hs
    rw [this, div_neg, add_assoc, add_assoc, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
  charge := T.charge t
  charge_opposite := T.isIntegralCharge.1 t
  charge_sum := T.charge_orderedEdge_sum t

/-- Its index is `1` exactly if the branching orients `t` as `μ`. -/
theorem DTriangulation.index_chargedTetrahedron_eq_one_iff (μ : TopManifold.ROrientation ℤ 3 W)
    (t : T.tri.Tet) : (T.chargedTetrahedron μ t).index = 1 ↔ IsPositive T μ t := by
  unfold ChargedTetrahedron.index DTriangulation.chargedTetrahedron
  rw [mul_assoc, Int.units_mul_self, mul_one]
  split_ifs with h <;> simp [h]

/-- Common determinations for the modular triple of `t`: an `N`-th root function that takes the
numerators to their roots `p' i`, and two equal ones to the root of one of them. -/
def DTriangulation.roots [NeZero N] (μ : TopManifold.ROrientation ℤ 3 W) (t : T.tri.Tet) :
    (T.chargedTetrahedron μ t).Roots N where
  numerator := numerator T t
  numerator_sum := numerator_sum_eq_zero T t
  modulus_eq _ := rfl
  determination := Function.extend (numerator T t) (numeratorRoot T N t) (· ^ (N : ℂ)⁻¹)
  determination_pow p := by
    by_cases h : ∃ i, numerator T t i = p
    · rw [Function.extend_def, dif_pos h, numeratorRoot_pow_eq, h.choose_spec]
    · rw [Function.extend_apply' _ _ _ h, Complex.cpow_nat_inv_pow _ (NeZero.ne N)]

/-- The `N`-th roots of unity that turn these determinations into the roots `p' i`: all are `1`
unless two equal numerators have different roots. -/
def DTriangulation.turn [NeZero N] (μ : TopManifold.ROrientation ℤ 3 W) (t : T.tri.Tet)
    (i : Fin 3) : rootsOfUnity N ℂ :=
  rootsOfUnity.mkOfPowEq (numeratorRoot T N t i / (T.roots N μ t).root i) <| by
    rw [div_pow, numeratorRoot_pow_eq, ChargedTetrahedron.Roots.root,
      (T.roots N μ t).determination_pow]
    exact div_self (numerator_apply_ne_zero T t i)

/-- The turned roots are the roots `p' i`. -/
theorem DTriangulation.turn_roots [NeZero N] (μ : TopManifold.ROrientation ℤ 3 W) (t : T.tri.Tet) :
    (T.roots N μ t).turn (T.turn N μ t) = numeratorRoot T N t := funext fun i =>
  div_mul_cancel₀ _ fun h => numerator_apply_ne_zero T t i <| by
    rw [← (T.roots N μ t).determination_pow (numerator T t i)]
    exact (congrArg (· ^ N) h).trans (zero_pow (NeZero.ne N))

/-- The face of the triangulation opposite to the vertex `v k` of the tetrahedron `t`. -/
def DTriangulation.oppositeFace (t : T.tri.Tet) (k : Fin 4) : T.tri.Face :=
  (T.tri.side.symm (t, T.vertex t k)).1

/-- The normalised quantum hyperbolic state sum `H_N` of a charged D-triangulation: `N` to the
minus the number of vertices times the sum, over the states of the faces in `ℤ / N`, of the
products over the tetrahedra of the entries of the symmetrised quantum dilogarithms of their
charged `I`-tetrahedra.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.29
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.19
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.22
Convention: `N > 1` is odd in the source, other `N` are a default; `α, β, γ, δ` are the states of the faces opposite to `v₃, v₁, v₂, v₀`, so that `(01)` acts on the first factors, `(23)` on the second, as on p.22; the roots are chosen in common through the edges, so equal numerators can have different ones. -/
def stateSum [NeZero N] (μ : TopManifold.ROrientation ℤ 3 W) : ℂ :=
  ((N : ℂ) ^ Nat.card T.tri.Vertex)⁻¹ *
    ∑ σ : T.tri.Face → ZMod N, ∏ t : T.tri.Tet,
      symDilog N (T.chargedTetrahedron μ t) (T.roots N μ t)
        (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1))
        (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0)) (T.turn N μ t)

/-- The homeomorphism `f` carries the orientation `μ` to `μ'`: at every point the induced map of
local homology takes the one generator to the other.

See more: standard textbooks
Convention: for closed connected manifolds one point would suffice; every point is asked. -/
def IsOrientationPreserving {W' : Type u} [TopologicalSpace W']
    (μ : TopManifold.ROrientation ℤ 3 W) (μ' : TopManifold.ROrientation ℤ 3 W') (f : W ≃ₜ W') :
    Prop :=
  ∀ x, (homologyAlong.map ℤ f f.continuous f.injective x 3).hom (μ.toFun x).val =
    (μ'.toFun (f x)).val

/-- The affine tetrahedron of `ℝ³` with vertices `(-1, -1, -1)` and the three unit vectors, as a
positively oriented simplex around `0`, carried to `S³`. -/
def sphereSimplex : C(stdSimplex ℝ (Fin 4), Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun x := Knot.stereoInv !₂[x.1 1 - x.1 0, x.1 2 - x.1 0, x.1 3 - x.1 0]
  continuous_toFun := by
    have h : ∀ i, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    refine Knot.contMDiff_stereoInv.continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    exacts [(h 1).sub (h 0), (h 2).sub (h 0), (h 3).sub (h 0)]

/-- An orientation of the unit sphere `S³` of `ℝ⁴` is the orientation as the boundary of the
ball, outward normal first; equivalently the stereographic projection from `(0, 0, 0, 1)` carries
it to the standard orientation of `ℝ³`, which is read at the point over `0`.

See more: standard textbooks
Convention: local orientations are classes of singular simplices with their vertices in order, a simplex of `ℝ³` being positive when its edge vectors from the first vertex are. -/
def IsOutwardFirstOrientation
    (μ : TopManifold.ROrientation ℤ 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  relativeHomology.ofSimplex ℤ (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      ({Knot.stereoInv 0}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (subset_univ _) 3 sphereSimplex = (μ.toFun (Knot.stereoInv 0)).val

end QuantumHyperbolic

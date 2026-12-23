import Canon.Tangle.Higher.FramedSubmanifold
import Canon.Tangle.Higher.Framing.Sanity
import Canon.Tangle.Higher.Tang

/-!
# Tests for framed submanifolds as objects

The tests check `HigherTangle.FramedSubmanifold` against the `k`-framed submanifolds of a manifold
with an `n`-framing.

*The `n`-framing.*  The `n`-framings of a manifold of dimension `m` are the linear
trivialisations of its tangent bundle stabilised by a space of dimension `n - m`.  The manifold
is an `n`-framed submanifold of itself, and each of its points, if it has no boundary, an
`(n - m)`-framed one; such is a point of the sphere `Sᵐ` with its `(m + 1)`-framing.

*The index.*  There is no `k`-framed submanifold for `k > n`.  The tangent spaces of the subset
of a `k`-framed submanifold, stabilised as the framing stabilises the manifold, have dimension
`k`; so the subset has codimension `n - k` in the manifold.

*The homotopy.*  The laws of a `k`-framed submanifold are those of a framing, in the sense of
`HigherTangle.Framing`, of its subset in codimension `n - k`.  The homotopy starts at the Gauss
map (its planes at time `0` are orthogonal to the images under the framing of the stabilised
tangent spaces) and ends at a constant map.  The end plane is not a datum: a nonempty `k`-framed
submanifold has exactly one, there is exactly one empty `k`-framed submanifold, and the
`k`-framed submanifolds with a given subset and a given end plane are the framings of
codimension `n - k` of the subset with that base plane; any plane of dimension `n - k` may be
prescribed as the end plane.  The part of a `k`-framed submanifold in an open set is a
`k`-framed submanifold.

*A Euclidean space framed by itself.*  A linear subspace of dimension `k`, with its orthogonal
complement at both ends; the open right half of the unit circle of the plane, whose Gauss map is
not constant; a circle in space; a finite set for `k = 0`, in exactly one way.  The whole unit
circle of the plane is the subset of no `1`-framed submanifold of the plane, and the closed
half-line is the subset of no `1`-framed submanifold of the line.

*Stabilisation.*  For the `3`-framing of the plane the unit circle is the subset of a `2`-framed
submanifold.

*Boundary and corners.*  In a half-space a coordinate hyperplane across the boundary is the
subset of a framed submanifold and the boundary is not; no `k`-framed submanifold of a quadrant
of dimension `n > k` passes through the corner.

*Dependence on the framing.*  The unit circle of the punctured plane is the subset of a
`1`-framed submanifold for the framing `v ↦ v z⁻¹` and of none for the framing by the identity.
-/

namespace HigherTangle

namespace FramedSubmanifold

namespace Sanity

open HigherBord Module Bundle

open scoped Manifold ContDiff

/-! ### The data of a framed submanifold -/

section Ambient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {τ : StableFraming I X W V} {k : ℕ}

/-- Two `k`-framed submanifolds with the same subset and the same planes are equal. -/
theorem eq_of_carrier_eq {S T : FramedSubmanifold τ k} (h : S.carrier = T.carrier)
    (h' : ∀ (x : X) (hx : x ∈ S.carrier) (hx' : x ∈ T.carrier) (t : unitInterval),
      S.toFun ⟨x, hx⟩ t = T.toFun ⟨x, hx'⟩ t) : S = T := by
  rcases S with ⟨M, hM, hs, f, hc, h0, h1⟩
  rcases T with ⟨N, hN, hs', g, hc', h0', h1'⟩
  obtain rfl : M = N := h
  obtain rfl : f = g := funext fun x => funext fun t => h' x.1 x.2 x.2 t
  rfl

omit [FiniteDimensional ℝ V] in
/-- The `n`-framing: a stable framing of a manifold of dimension `m` with values in a space of
dimension `n` is stabilised by a space of dimension `n - m`. -/
theorem finrank_add_finrank_stabiliser [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (τ : StableFraming I X W V) (x : X) : finrank ℝ E + finrank ℝ W = finrank ℝ V :=
  Framing.Sanity.finrank_add_of_stableFraming τ x

omit [FiniteDimensional ℝ V] in
/-- The `n`-framings are the trivialisations of the stabilised tangent bundle: a framing `τ`
corresponds to the homeomorphism `(x, y) ↦ (x, τ_x y)` of the total space of the direct sum of
the tangent bundle and the trivial bundle with fibre `W` with the product `X × V`, and every
homeomorphism of these spaces over `X` that is linear on the fibres comes from exactly one
framing. -/
theorem exists_stableFraming_equiv_trivialization :
    ∃ Φ : StableFraming I X W V ≃
        {φ : TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) ≃ₜ X × V //
          (∀ p, (φ p).1 = p.1) ∧
            ∀ x : X, IsLinearMap ℝ fun y : TangentSpace I x × W => (φ ⟨x, y⟩).2},
      ∀ (τ : StableFraming I X W V)
        (p : TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W)),
        (Φ τ).1 p = (p.1, τ.equivAt p.1 p.2) :=
  Framing.Sanity.exists_equiv_trivialization

/-- There is no `k`-framed submanifold of a manifold with an `n`-framing for `k > n`. -/
theorem isEmpty_of_finrank_lt (τ : StableFraming I X W V) (h : finrank ℝ V < k) :
    IsEmpty (FramedSubmanifold τ k) :=
  ⟨fun S => absurd S.le (not_le.2 h)⟩

/-- The laws of a `k`-framed submanifold are those of a framing of its subset in codimension
`n - k`: for some plane `P₀` the subset has a framing with base plane `P₀` whose homotopy is
that of the framed submanifold. -/
theorem exists_framing (S : FramedSubmanifold τ k) :
    ∃ (P₀ : Submodule ℝ V) (F : Framing τ (finrank ℝ V - k) S.carrier P₀),
      F.toFun = S.toFun := by
  obtain ⟨P₀, hP₀⟩ := S.map_one
  exact ⟨P₀, ⟨S.isSubmanifold, S.toFun, S.continuous_toFun, S.map_zero, hP₀⟩, rfl⟩

/-- A framing of codimension `c` of a subset, with `c + k = n`, makes the subset a `k`-framed
submanifold with the planes of the framing. -/
theorem exists_of_framing {c : ℕ} (h : c + k = finrank ℝ V) {M₀ : Set X} {P₀ : Submodule ℝ V}
    (F : Framing τ c M₀ P₀) :
    ∃ S : FramedSubmanifold τ k, S.carrier = M₀ ∧
      ∀ (x : X) (hx : x ∈ S.carrier) (hx' : x ∈ M₀) (t : unitInterval),
        (S.toFun ⟨x, hx⟩ t).toSubmodule = (F.toFun ⟨x, hx'⟩ t).toSubmodule := by
  obtain rfl : c = finrank ℝ V - k := by omega
  exact ⟨⟨M₀, by omega, F.isSubmanifold, F.toFun, F.continuous_toFun, F.map_zero, P₀, F.map_one⟩,
    rfl, fun x hx hx' t => rfl⟩

/-- The planes of a `k`-framed submanifold are those of a framing of codimension `c` of its
subset, for `c + k = n`. -/
theorem exists_framing_toSubmodule_eq (S : FramedSubmanifold τ k) {c : ℕ}
    (h : c + k = finrank ℝ V) :
    ∃ (P₀ : Submodule ℝ V) (F : Framing τ c S.carrier P₀),
      ∀ (x : S.carrier) (t : unitInterval),
        (F.toFun x t).toSubmodule = (S.toFun x t).toSubmodule := by
  obtain rfl : c = finrank ℝ V - k := by omega
  obtain ⟨P₀, F, hF⟩ := exists_framing S
  exact ⟨P₀, F, fun x t => by rw [hF]⟩

/-- The homotopy of a framed submanifold starts at the Gauss map of `Canon.Tangle.Higher.Framing`:
its plane at time `0` is the Gauss plane `τ.gaussPlane` of the subset. -/
theorem toSubmodule_toFun_zero (S : FramedSubmanifold τ k) (x : S.carrier) :
    (S.toFun x 0).toSubmodule = τ.gaussPlane S.carrier x :=
  S.map_zero x

/-- The plane at time `0` is normal to the subset: it is orthogonal to the image under the
framing of every tangent vector of the subset paired with any vector of the stabilising space. -/
theorem inner_toFun_zero (S : FramedSubmanifold τ k) (x : S.carrier) {u : V}
    (hu : u ∈ (S.toFun x 0).toSubmodule) {v : TangentSpace I (x : X)}
    (hv : v ∈ tangentSpaceAt I S.carrier x) (w : W) : inner ℝ u (τ.equivAt x (v, w)) = 0 := by
  obtain ⟨P₀, F, hF⟩ := exists_framing S
  rw [← hF] at hu
  exact Framing.Sanity.inner_eq_zero F x hu hv w

/-- The homotopy of a framed submanifold ends at a constant map. -/
theorem toFun_one_eq (S : FramedSubmanifold τ k) (x y : S.carrier) :
    S.toFun x 1 = S.toFun y 1 := by
  obtain ⟨P₀, F, hF⟩ := exists_framing S
  rw [← hF]
  exact Framing.Sanity.toFun_one_eq F x y

/-- The index: the tangent space of the subset of a `k`-framed submanifold, stabilised by the
space that stabilises the manifold, has dimension `k`. -/
theorem finrank_tangentSpaceAt_add [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (S : FramedSubmanifold τ k) (x : S.carrier) :
    finrank ℝ (tangentSpaceAt I S.carrier x) + finrank ℝ W = k := by
  obtain ⟨P₀, F, -⟩ := exists_framing S
  have h := Framing.Sanity.finrank_tangentSpaceAt_add F x
  have hk := S.le
  omega

/-- The codimension: the subset of a `k`-framed submanifold of a manifold of dimension `m` with
an `n`-framing has dimension `m - (n - k)`. -/
theorem finrank_tangentSpaceAt_add_sub [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (S : FramedSubmanifold τ k) (x : S.carrier) :
    finrank ℝ (tangentSpaceAt I S.carrier x) + (finrank ℝ V - k) = finrank ℝ E := by
  have h := finrank_tangentSpaceAt_add S x
  have h' := Framing.Sanity.finrank_add_of_stableFraming τ (x : X)
  have hk := S.le
  omega

/-- The `k`-framed submanifolds with subset `M₀` whose homotopy ends at the plane `P₀` are the
framings of `M₀` of codimension `c = n - k` with base plane `P₀`. -/
theorem exists_carrier_eq_and_toFun_one_iff {c : ℕ} (h : c + k = finrank ℝ V) (M₀ : Set X)
    (P₀ : Submodule ℝ V) :
    (∃ S : FramedSubmanifold τ k, S.carrier = M₀ ∧
        ∀ x : S.carrier, (S.toFun x 1).toSubmodule = P₀) ↔ Nonempty (Framing τ c M₀ P₀) := by
  obtain rfl : c = finrank ℝ V - k := by omega
  constructor
  · rintro ⟨S, rfl, hS⟩
    obtain ⟨Q, F, hF⟩ := exists_framing S
    exact ⟨{ isSubmanifold := F.isSubmanifold
             toFun := F.toFun
             continuous_toFun := F.continuous_toFun
             map_zero := F.map_zero
             map_one := fun x => by rw [hF]; exact hS x }⟩
  · rintro ⟨F⟩
    exact ⟨⟨M₀, by omega, F.isSubmanifold, F.toFun, F.continuous_toFun, F.map_zero, P₀,
      F.map_one⟩, rfl, F.map_one⟩

/-- The end plane may be prescribed.  For every plane `P₁` of dimension `c = n - k`, a subset is
the subset of a `k`-framed submanifold exactly when it has a framing of codimension `c` with base
plane `P₁`: leaving the constant map out of the data loses nothing, and the `k`-framed
submanifolds are those of the tangle categories, whose framings end at a fixed plane. -/
theorem exists_carrier_eq_iff {c : ℕ} (h : c + k = finrank ℝ V) (M₀ : Set X)
    {P₁ : Submodule ℝ V} (h₁ : finrank ℝ P₁ = c) :
    (∃ S : FramedSubmanifold τ k, S.carrier = M₀) ↔ Nonempty (Framing τ c M₀ P₁) := by
  rw [← Framing.exists_nonempty_iff h₁]
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨P₀, F, -⟩ := exists_framing_toSubmodule_eq S h
    exact ⟨P₀, ⟨F⟩⟩
  · rintro ⟨P₀, ⟨F⟩⟩
    obtain ⟨S, hS, -⟩ := exists_of_framing h F
    exact ⟨S, hS⟩

/-- A nonempty `k`-framed submanifold has exactly one end plane, of dimension `n - k`. -/
theorem existsUnique_toFun_one (S : FramedSubmanifold τ k) (hS : S.carrier.Nonempty) :
    ∃! P₀ : Submodule ℝ V, finrank ℝ P₀ + k = finrank ℝ V ∧
      ∀ x : S.carrier, (S.toFun x 1).toSubmodule = P₀ := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨(S.toFun ⟨x₀, hx₀⟩ 1).toSubmodule, ⟨?_, fun x => ?_⟩,
    fun Q hQ => (hQ.2 ⟨x₀, hx₀⟩).symm⟩
  · have h1 : finrank ℝ (S.toFun ⟨x₀, hx₀⟩ 1).toSubmodule = finrank ℝ V - k :=
      (S.toFun ⟨x₀, hx₀⟩ 1).2.2
    have hk := S.le
    omega
  · rw [toFun_one_eq S x ⟨x₀, hx₀⟩]

/-- For `k ≤ n` there is exactly one empty `k`-framed submanifold: no end plane has to be chosen
for it. -/
theorem existsUnique_carrier_eq_empty (τ : StableFraming I X W V) (hk : k ≤ finrank ℝ V) :
    ∃! S : FramedSubmanifold τ k, S.carrier = ∅ := by
  obtain ⟨F⟩ := Framing.Sanity.nonempty_empty τ (finrank ℝ V - k) ⊥
  refine ⟨⟨∅, hk, F.isSubmanifold, F.toFun, F.continuous_toFun, F.map_zero, ⊥, F.map_one⟩, rfl,
    fun T hT => eq_of_carrier_eq hT fun x hx => ?_⟩
  rw [hT] at hx
  exact hx.elim

/-- The part of a framed submanifold in an open subset of the manifold is a framed submanifold,
with the same planes. -/
theorem exists_carrier_eq_inter (S : FramedSubmanifold τ k) {U : Set X} (hU : IsOpen U) :
    ∃ T : FramedSubmanifold τ k, T.carrier = S.carrier ∩ U ∧
      ∀ (x : X) (hx : x ∈ T.carrier) (hx' : x ∈ S.carrier) (t : unitInterval),
        T.toFun ⟨x, hx⟩ t = S.toFun ⟨x, hx'⟩ t := by
  obtain ⟨P₀, F, hF⟩ := exists_framing S
  refine ⟨⟨S.carrier ∩ U, S.le, (F.restrict hU).isSubmanifold, (F.restrict hU).toFun,
    (F.restrict hU).continuous_toFun, (F.restrict hU).map_zero, P₀, (F.restrict hU).map_one⟩,
    rfl, fun x hx hx' t => ?_⟩
  rw [← hF]
  rfl

/-- A manifold with an `n`-framing, with or without boundary and corners, is an `n`-framed
submanifold of itself. -/
theorem exists_carrier_eq_univ [FiniteDimensional ℝ E] (τ : StableFraming I X W V) :
    ∃ S : FramedSubmanifold τ (finrank ℝ V), S.carrier = Set.univ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨⟨F⟩, -⟩ := Framing.Sanity.nonempty_univ τ
  obtain ⟨S, hS, -⟩ := exists_of_framing (k := finrank ℝ V) (zero_add _) F
  exact ⟨S, hS⟩

/-- A point of a manifold without boundary, of dimension `m`, with an `n`-framing is an
`(n - m)`-framed submanifold: `n - m` is the dimension of the stabilising space. -/
theorem exists_carrier_eq_singleton [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    [I.Boundaryless] (τ : StableFraming I X W V) (x : X) :
    ∃ S : FramedSubmanifold τ (finrank ℝ W), S.carrier = {x} := by
  obtain ⟨F⟩ := Framing.Sanity.nonempty_singleton τ x
  obtain ⟨S, hS, -⟩ := exists_of_framing (k := finrank ℝ W)
    (Framing.Sanity.finrank_add_of_stableFraming τ x) F
  exact ⟨S, hS⟩

end Ambient

/-! ### A Euclidean space framed by itself -/

section Euclidean

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear subspace `K` of dimension `k` is the subset of a `k`-framed submanifold whose planes
at both ends are the orthogonal complement of `K`. -/
theorem exists_carrier_eq_submodule (K : Submodule ℝ E) :
    ∃ S : FramedSubmanifold (StableFraming.self E) (finrank ℝ K), S.carrier = K ∧
      ∀ x : S.carrier, (S.toFun x 0).toSubmodule = Kᗮ ∧ (S.toFun x 1).toSubmodule = Kᗮ := by
  obtain ⟨F⟩ := Framing.Sanity.nonempty_submodule K
  obtain ⟨S, hS, h⟩ := exists_of_framing (k := finrank ℝ K)
    (by rw [add_comm]; exact K.finrank_add_finrank_orthogonal) F
  exact ⟨S, hS, fun x => ⟨(h x x.2 (hS.subset x.2) 0).trans
    (Framing.Sanity.toFun_zero_submodule K F ⟨x, hS.subset x.2⟩),
    (h x x.2 (hS.subset x.2) 1).trans (F.map_one ⟨x, hS.subset x.2⟩)⟩⟩

/-- A finite subset of `E` is the subset of exactly one `0`-framed submanifold: points carry no
framing data. -/
theorem existsUnique_carrier_eq_finite {A : Set E} (hA : A.Finite) :
    ∃! S : FramedSubmanifold (StableFraming.self E) 0, S.carrier = A := by
  obtain ⟨F⟩ := Framing.Sanity.nonempty_finite hA
  obtain ⟨S, hS, -⟩ := exists_of_framing (k := 0) (add_zero _) F
  refine ⟨S, hS, fun T hT => eq_of_carrier_eq (hT.trans hS.symm) fun x hx hx' t => ?_⟩
  have key : ∀ P Q : RealGrassmannian (finrank ℝ E - 0) E,
      P.toSubmodule = Q.toSubmodule → P = Q :=
    fun P Q h => Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff P.2.1 Q.2.1).mpr h)
  refine key _ _ ?_
  have htop : ∀ P : RealGrassmannian (finrank ℝ E - 0) E, P.toSubmodule = ⊤ := fun P =>
    Submodule.eq_top_of_finrank_eq P.2.2
  rw [htop, htop]

/-- The closed half-line is the subset of no `1`-framed submanifold of the line: it is not a
submanifold at its end point. -/
theorem not_exists_carrier_eq_Ici :
    ¬ ∃ S : FramedSubmanifold (StableFraming.self ℝ) 1, S.carrier = Set.Ici (0 : ℝ) := by
  rintro ⟨S, hS⟩
  obtain ⟨P₀, F, -⟩ := exists_framing_toSubmodule_eq S (c := 0) (by simp)
  rw [hS] at F
  exact not_exists_isLocalEquation_Ici (F.exists_isLocalEquation 0 Set.self_mem_Ici)

/-- The open right half of the unit circle of the plane is the subset of a `1`-framed
submanifold of the plane: the plane at time `0` at the point `z` is the line through `z`, which
depends on `z`, and the homotopy ends at the real axis. -/
theorem exists_carrier_eq_halfCircle :
    ∃ S : FramedSubmanifold (StableFraming.self ℂ) 1,
      S.carrier = Metric.sphere (0 : ℂ) 1 ∩ {z | 0 < z.re} ∧
        ∀ z : S.carrier, (S.toFun z 0).toSubmodule = ℝ ∙ (z : ℂ) ∧
          (S.toFun z 1).toSubmodule = ℝ ∙ (1 : ℂ) := by
  obtain ⟨F⟩ := Framing.Sanity.nonempty_halfCircle
  obtain ⟨S, hS, h⟩ := exists_of_framing (k := 1) (by simp [Complex.finrank_real_complex]) F
  exact ⟨S, hS, fun z => ⟨(h z z.2 (hS.subset z.2) 0).trans
    (Framing.Sanity.toFun_zero_halfCircle _ F ⟨z, hS.subset z.2⟩),
    (h z z.2 (hS.subset z.2) 1).trans (F.map_one ⟨z, hS.subset z.2⟩)⟩⟩

/-- The unit circle of the plane is the subset of no `1`-framed submanifold of the plane with
its `2`-framing by itself. -/
theorem not_exists_carrier_eq_circle :
    ¬ ∃ S : FramedSubmanifold (StableFraming.self ℂ) 1, S.carrier = Metric.sphere (0 : ℂ) 1 := by
  rintro ⟨S, hS⟩
  obtain ⟨P₀, F, -⟩ := exists_framing_toSubmodule_eq S (c := 1)
    (by simp [Complex.finrank_real_complex])
  rw [hS] at F
  exact (Framing.Sanity.isEmpty_circle P₀).false F

/-- The round circle of the horizontal plane of `ℝ³` is the subset of a `1`-framed submanifold of
`ℝ³` with its `3`-framing by itself, whose homotopy ends at the horizontal plane and whose Gauss
map is not constant. -/
theorem exists_carrier_eq_spaceCircle :
    ∃ S : FramedSubmanifold (StableFraming.self (EuclideanSpace ℝ (Fin 3))) 1,
      S.carrier = {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0} ∧
        (∀ (x : S.carrier) (w : EuclideanSpace ℝ (Fin 3)),
          w ∈ (S.toFun x 1).toSubmodule ↔ w 2 = 0) ∧
        ∃ x y : S.carrier, (S.toFun x 0).toSubmodule ≠ (S.toFun y 0).toSubmodule := by
  obtain ⟨Q, hQ, ⟨F⟩⟩ := Framing.Sanity.nonempty_spaceCircle
  obtain ⟨S, hS, h⟩ := exists_of_framing (k := 1) (by simp) F
  refine ⟨S, hS, fun x w => ?_, ?_⟩
  · rw [h x x.2 (hS.subset x.2) 1, F.map_one ⟨x, hS.subset x.2⟩]
    exact hQ w
  · obtain ⟨x, y, hxy⟩ := Framing.Sanity.exists_toFun_zero_spaceCircle_ne F
    refine ⟨⟨x, hS.superset x.2⟩, ⟨y, hS.superset y.2⟩, fun he => hxy ?_⟩
    rw [h x (hS.superset x.2) x.2 0, h y (hS.superset y.2) y.2 0] at he
    exact Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (F.toFun x 0).2.1
      (F.toFun y 0).2.1).mpr he)

end Euclidean

/-! ### Stabilisation -/

/-- For the `3`-framing of the plane, the isomorphism of `ℂ × ℝ` with `ℝ³`, the unit circle is
the subset of a `2`-framed submanifold; its plane at time `0` at the point `z` is the line
through `(re z, im z, 0)`. -/
theorem exists_carrier_eq_circle_stable :
    ∃ S : FramedSubmanifold (StableFraming.const 𝓘(ℝ, ℂ) planeLineEquiv) 2,
      S.carrier = Metric.sphere (0 : ℂ) 1 ∧
        ∀ z : S.carrier, (S.toFun z 0).toSubmodule =
          ℝ ∙ (!₂[(z : ℂ).re, (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨F⟩ := Framing.Sanity.nonempty_circle_stable
  obtain ⟨S, hS, h⟩ := exists_of_framing (k := 2) (by simp) F
  exact ⟨S, hS, fun z => (h z z.2 (hS.subset z.2) 0).trans
    (Framing.Sanity.toFun_zero_circle_stable F ⟨z, hS.subset z.2⟩)⟩

/-! ### Boundary and corners -/

/-- In the half-space `x₀ ≥ 0` of dimension `n`, framed by the vector space around it, the
coordinate hyperplane `x_j = 0` with `j ≠ 0`, which crosses the boundary transversely, is the
subset of an `(n - 1)`-framed submanifold. -/
theorem exists_carrier_eq_halfSpace_hyperplane {n : ℕ} [NeZero n] {j : Fin n} (hj : j ≠ 0) :
    ∃ S : FramedSubmanifold (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) (n - 1),
      S.carrier = {y : EuclideanHalfSpace n | y.1 j = 0} := by
  obtain ⟨F⟩ := Framing.Sanity.nonempty_halfSpace_hyperplane hj
  have hn := NeZero.pos n
  obtain ⟨S, hS, -⟩ := exists_of_framing (k := n - 1) (by simp; omega) F
  exact ⟨S, hS⟩

/-- The boundary of the half-space of dimension `n` is the subset of no `k`-framed submanifold
with `k < n`: it does not meet itself transversely. -/
theorem not_exists_carrier_eq_halfSpace_boundary {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) :
    ¬ ∃ S : FramedSubmanifold (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) k,
      S.carrier = {y : EuclideanHalfSpace n | y.1 0 = 0} := by
  rintro ⟨S, hS⟩
  obtain ⟨P₀, F, -⟩ := exists_framing_toSubmodule_eq S (c := n - k - 1 + 1) (by simp; omega)
  rw [hS] at F
  exact (Framing.Sanity.isEmpty_halfSpace_boundary (n - k - 1) P₀).false F

/-- No `k`-framed submanifold of a quadrant of dimension `n > k` passes through the corner. -/
theorem zero_notMem_carrier_quadrant {n k : ℕ} (hk : k < n)
    (S : FramedSubmanifold (StableFraming.const (modelWithCornersEuclideanQuadrant n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) k) :
    (0 : EuclideanQuadrant n) ∉ S.carrier := fun h0 => by
  obtain ⟨P₀, F, -⟩ := exists_framing_toSubmodule_eq S (c := n - k - 1 + 1) (by simp; omega)
  exact (Framing.Sanity.isEmpty_quadrant_of_corner_mem h0 (n - k - 1) P₀).false F

/-! ### Dependence on the framing -/

/-- The unit circle of the punctured plane is the subset of a `1`-framed submanifold for the
framing `v ↦ v z⁻¹` of the punctured plane. -/
theorem exists_carrier_eq_puncturedPlane_circle :
    ∃ τ : StableFraming 𝓘(ℝ, ℂ) ℂˣ (Fin 0 → ℝ) ℂ,
      (∀ (z : ℂˣ) (v : ℂ) (w : Fin 0 → ℝ), τ.equivAt z (v, w) = v * ((z⁻¹ : ℂˣ) : ℂ)) ∧
        ∃ S : FramedSubmanifold τ 1, S.carrier = Units.val ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  obtain ⟨τ, hτ, -, ⟨F⟩⟩ := Framing.Sanity.exists_puncturedPlane_circle
  obtain ⟨S, hS, -⟩ := exists_of_framing (k := 1) (by simp [Complex.finrank_real_complex]) F
  exact ⟨τ, hτ, S, hS⟩

/-- The unit circle of the punctured plane is the subset of no `1`-framed submanifold for the
framing of the punctured plane by the identity. -/
theorem not_exists_carrier_eq_puncturedPlane_circle
    (τ : StableFraming 𝓘(ℝ, ℂ) ℂˣ (Fin 0 → ℝ) ℂ)
    (hτ : ∀ (z : ℂˣ) (v : ℂ) (w : Fin 0 → ℝ), τ.equivAt z (v, w) = v) :
    ¬ ∃ S : FramedSubmanifold τ 1, S.carrier = Units.val ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  rintro ⟨S, hS⟩
  obtain ⟨P₀, F, -⟩ := exists_framing_toSubmodule_eq S (c := 1)
    (by simp [Complex.finrank_real_complex])
  rw [hS] at F
  exact (Framing.Sanity.isEmpty_puncturedPlane_circle τ hτ P₀).false F

/-! ### A curved manifold -/

/-- A point of the sphere.  The unit sphere of `ℝ^(m+1)`, a manifold of dimension `m`, has the
`(m+1)`-framing `(v, s) ↦ v + s z` at the point `z`, the tangent vector `v` being taken in
`ℝ^(m+1)` by the derivative of the inclusion.  For it every point `z` is a `1`-framed
submanifold, whose plane at time `0` is the hyperplane orthogonal to `z`. -/
theorem exists_carrier_eq_sphere_singleton (m : ℕ) :
    ∃ τ : StableFraming (𝓡 m) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ℝ
        (EuclideanSpace ℝ (Fin (m + 1))),
      (∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (v : TangentSpace (𝓡 m) z)
          (s : ℝ), τ.equivAt z (v, s) =
            mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
              EuclideanSpace ℝ (Fin (m + 1))) z v + s • (z : EuclideanSpace ℝ (Fin (m + 1)))) ∧
        ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          ∃ S : FramedSubmanifold τ 1, S.carrier = {z} ∧
            ∀ x : S.carrier, (S.toFun x 0).toSubmodule =
              (ℝ ∙ (z : EuclideanSpace ℝ (Fin (m + 1))))ᗮ := by
  obtain ⟨τ, hτ, h⟩ := Framing.Sanity.exists_sphere_singleton m
  refine ⟨τ, hτ, fun z => ?_⟩
  obtain ⟨hg, ⟨F⟩⟩ := h z
  obtain ⟨S, hS, hF⟩ := exists_of_framing (k := 1) (by simp) F
  refine ⟨S, hS, fun x => ?_⟩
  have hx : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) = z := hS.subset x.2
  rw [hF x x.2 (hS.subset x.2) 0, F.map_zero, ← hg]
  exact congrArg _ hx

end Sanity

end FramedSubmanifold

end HigherTangle

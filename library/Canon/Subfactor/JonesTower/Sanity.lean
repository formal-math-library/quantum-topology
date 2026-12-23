import Canon.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.BasicConstruction
import Canon.Lemmas.Subfactor.BasicConstructionCommutant
import Canon.Lemmas.Subfactor.BasicConstructionFactor
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.Subfactor.JonesProjectionFiniteDimensional
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Subfactor.Witnesses.JonesTowerAmplification
import Canon.Lemmas.Subfactor.JonesTowerBasis
import Canon.Lemmas.Subfactor.JonesTowerLevelTwo
import Canon.Lemmas.Subfactor.JonesTowerOnSpace
import Canon.Lemmas.Subfactor.JonesTowerRestart
import Canon.Lemmas.Subfactor.TensorJonesTower
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Subfactor.Witnesses.InfiniteIndex
import Canon.Subfactor.Witnesses.IntervalSubfactor
import Canon.Subfactor.Witnesses.CuntzFamily
import Canon.Subfactor.Witnesses.MatrixAmplification
import Canon.Subfactor.Witnesses.SelfSimilarTower
import Canon.Subfactor.Witnesses.TemperleyLiebTower

/-!
# Tests for Jones towers

The Jones projection on `L²` (`Subfactor.IsJonesProjection`):

* A Jones projection of `A₀ ⊆ A₁` is a self-adjoint idempotent, and it is not zero when
  `tr 1 = 1`; it commutes with `A₀`; when `tr` is tracial on `A₁` it implements the
  trace-preserving conditional expectation: `e * x * e = E x * e`; and it is `1` when `A₀ = A₁`.
  A tracial functional for which a Jones projection exists is strictly positive on `star x * x`,
  `x ≠ 0`.

The Jones tower of a subfactor (`Subfactor.IsJonesTower`):

* The algebraic characterisation: a tower over a finite-index inclusion `N ⊆ M` of factors of
  type II₁, with `T 1` a trace-preserving copy of `M` carrying `N` onto `T 0`, is the Jones tower
  exactly when `tr` is a normalised, strictly positive trace on every level, the `e (k + 1)` are
  projections with `e x e = E(x) e`, the level `T (k + 2)` is the span of the products `x e y`
  with `x`, `y` in `T (k + 1)`, and `tr (x e (k + 1)) = tr (e 1) tr (x)`.
* The trace of a Jones tower is normalised and strictly positive on every level.
* The Jones projections: they are projections, distant ones commute, they commute with the
  lower levels and lie in the relative commutants `(T 0)' ∩ T (k + 2)`, they satisfy the
  Temperley-Lieb relations with the index, they have trace `[M : N]⁻¹`, and the trace has the
  Markov property, also on the words in the Jones projections.
* The basic construction: `e x e = E(x) e` with `E(x)` unique, each level is the commutant of the
  Jones projection in the next level, the level after that is the span of the products `x e y`,
  its compression by the projection is the lower level, every level has trivial centre, there
  is a finite basis of `M` over `N` with `∑ b e b⋆ = 1` and `∑ b b⋆ = [M : N]`, giving the basis
  `b e` of the next level, and the two basis expansions hold.
* Uniqueness: two Jones towers of the same inclusion are isomorphic level by level.
* Examples: the constant tower over a factor `M` of type II₁ is the Jones tower of `M ⊆ M`; for
  a factor `N` of type II₁ in the `n × n` matrices `M` over it, the tower
  `N ⊆ M_n ⊗ N ⊆ M_n ⊗ M_n ⊗ N ⊆ ⋯` is the Jones tower of `N ⊆ M`, with `τ = n⁻²`; both for the
  group von Neumann algebra of the permutations of `ℕ`.
* An inclusion of infinite index has no Jones tower; the first two levels coincide exactly at
  index `1`, so a constant tower is not the Jones tower of a factor in the `n × n` matrices over
  it for `n ≥ 2`; no level of a Jones tower is finite-dimensional.
* The tower of a Markov inclusion of finite-dimensional algebras (Banica, Proposition 13.21):
  the tower `ℂ ⊆ M_n ⊆ M_n ⊗ M_n ⊆ ⋯` of matrix algebras is built as the tower of a subfactor
  is. Its levels increase, its trace is tracial, each of its projections is the Jones
  projection of a level in the next one, the orthogonal projection of the space `L²` of the
  upper level onto that of the lower one, each level and its Jones projection generate the
  next level, and the Jones projections have trace `n⁻²`. Its levels are finite-dimensional, so
  it is the Jones tower of no subfactor; tensored with a factor of type II₁ it is the Jones
  tower of that factor in the matrices over it (Banica, Theorem 13.22, for the trivial group).
* Existence: every inclusion of factors of type II₁ of finite index has a Jones tower, and every
  finite value `r` of the index is the index of a subfactor with a Jones tower, whose Jones
  projections have trace `r⁻¹`.
* The first step on `L²(M)`: `M` acts on a Hilbert space with a cyclic vector `Ω` whose vector
  state is the trace; for every such action the level `T 2` of a Jones tower of `N ⊆ M` acts
  faithfully on the same space, extending the action of `M`, with `e 1` acting as the orthogonal
  projection onto the closure of `N Ω`, and its image is the star-algebra generated by `M` and
  that projection. For `M` on `L²(M)` this image is `J N' J`, with `J` the conjugation, and it
  is a von Neumann algebra: a factor of type II₁ in which `M` has index `[M : N]`; `N` is the
  part of `M` that commutes with the projection, and the commutant of `N` is the von Neumann
  algebra generated by the commutant of `M` and the projection. For a Pimsner–Popa basis `b`
  of `M` over `N`, the map `x ↦ tr (e 1) • ∑ b x b⋆` is the conditional expectation of the
  commutant of `N` onto the commutant of `M` (Jones, (4.1.5)).
* The next steps: the levels `T 1 ⊆ T 2 ⊆ …` with the projections `e 2, e 3, …` form a Jones
  tower again, and every inclusion `T (k + 1) ⊆ T (k + 2)` is a copy of an inclusion of factors
  of type II₁ on a Hilbert space, of the same index as `N ⊆ M`, whose trace is the trace of the
  tower.
* Towers of von Neumann algebras on one Hilbert space: every level has exactly one conditional
  expectation onto the level below that preserves the trace of the tower; the Jones projection
  implements it, and the expectation of the third level onto `M` sends `e 1` to `[M : N]⁻¹`.
  When the trace of the tower restricts to a trace of every level, the levels are factors of
  type II₁, every step `L k ⊆ L (k + 1)` has the index `[M : N]`, and the tower restarted at
  `L k` is the Jones tower of `L k ⊆ L (k + 1)`. Such towers exist at every index `n²`, together
  with the conditional expectation of `M` onto `N` that preserves the trace and a Pimsner–Popa
  basis of `M` over `N`; and every inclusion `N ⊆ M` of factors of type II₁ of finite index on
  a Hilbert space `H` has such a tower on `H` itself, with `L 0 = N` and `L 1 = M`.
-/

namespace Subfactor

namespace JonesTowerSanity

open BasicConstruction

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The Jones projection on `L²` -/

section JonesProjection

open scoped InnerProductSpace

variable {A₀ A₁ : StarSubalgebra ℂ B} {q : B}

/-- A Jones projection is a self-adjoint idempotent. -/
theorem isStarProjection_of_isJonesProjection (h : IsJonesProjection A₀ A₁ q tr) :
    IsStarProjection q := by
  obtain ⟨K, _, _, _, π, Ω, hinj, -, -, p, hp, hpq, -⟩ := h
  have h1 : p * p = p := hinj (by rw [map_mul, hp.isIdempotentElem.eq])
  have h2 : star p = p := hinj (by rw [map_star, hp.isSelfAdjoint.star_eq])
  rw [← hpq]
  exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

/-- Zero is not a Jones projection for a normalised trace: the space `L²(A₀, tr)` contains the
vector of the unit, which is not zero. -/
theorem not_isJonesProjection_zero (htr : tr 1 = 1) : ¬ IsJonesProjection A₀ A₁ 0 tr := by
  rintro ⟨K, _, _, _, π, Ω, hinj, hΩ, -, p, hp, hp0, hrange⟩
  have h1 : p = 0 := Subtype.ext hp0
  have h2 : Ω ∈ Set.range (π p) := by
    rw [hrange]
    exact subset_closure ⟨1, by rw [map_one, one_apply_eq_self], one_mem A₀⟩
  rw [h1, map_zero] at h2
  obtain ⟨ξ, hξ⟩ := h2
  have h3 := hΩ 1 (one_mem A₁)
  rw [← hξ, zero_apply, inner_zero_left, OneMemClass.coe_one, htr] at h3
  exact zero_ne_one h3

/-- The Jones projection of an algebra in itself is `1`: the space `L²(A₁, tr)` is all of the
Hilbert space. -/
theorem eq_one_of_isJonesProjection_self (h : IsJonesProjection A₁ A₁ q tr) : q = 1 := by
  obtain ⟨K, _, _, _, π, Ω, hinj, -, hdense, p, hp, hpq, hrange⟩ := h
  have h1 : Set.range (π p) = Set.univ := by rw [hrange, hdense.closure_eq]
  have h2 : π p = 1 := by
    ext ξ
    obtain ⟨η, rfl⟩ : ξ ∈ Set.range (π p) := by rw [h1]; exact Set.mem_univ ξ
    rw [one_apply_eq_self, ← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  have h3 : p = 1 := hinj (by rw [h2, map_one])
  rw [← hpq, h3, OneMemClass.coe_one]

/-- The Jones projection of `A₀ ⊆ A₁` commutes with `A₀`: the space `L²(A₀, tr)` is invariant
under `A₀`. -/
theorem mul_comm_of_isJonesProjection (h : IsJonesProjection A₀ A₁ q tr) (h01 : A₀ ≤ A₁) {a : B}
    (ha : a ∈ A₀) : q * a = a * q := by
  obtain ⟨K, _, _, _, π, Ω, hinj, -, -, p, hp, hpq, hrange⟩ := h
  have hpp : ∀ ξ, π p (π p ξ) = π p ξ := fun ξ => by
    rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  have hadj : ∀ ξ η, ⟪π p ξ, η⟫_ℂ = ⟪ξ, π p η⟫_ℂ := fun ξ η => by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hp.isSelfAdjoint.star_eq]
  have hfix : ∀ η ∈ closure {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ A₀}, π p η = η := by
    intro η hη
    rw [← hrange] at hη
    obtain ⟨ξ, rfl⟩ := hη
    exact hpp ξ
  have hinv : ∀ c : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q}), (c : B) ∈ A₀ →
      ∀ η ∈ closure {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ A₀},
        π c η ∈ closure {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ A₀} := by
    intro c hc η hη
    have h1 : π c η ∈ closure (π c '' {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ A₀}) :=
      image_closure_subset_closure_image (π c).continuous ⟨η, hη, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨_, ⟨b, rfl, hb⟩, rfl⟩
    exact ⟨c * b, by rw [map_mul, mul_apply_eq_comp], mul_mem hc hb⟩
  set a' : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q}) :=
    ⟨a, StarAlgebra.subset_adjoin ℂ _ (Or.inl (h01 ha))⟩ with ha'
  have hker : ∀ ζ, π p ζ = 0 → π p (π a' ζ) = 0 := by
    intro ζ hζ
    have h1 : π (star a') (π p (π a' ζ)) ∈ closure {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ A₀} :=
      hinv (star a') (star_mem ha) _ (by rw [← hrange]; exact ⟨_, rfl⟩)
    have h2 : ⟪π p (π a' ζ), π p (π a' ζ)⟫_ℂ = 0 :=
      calc ⟪π p (π a' ζ), π p (π a' ζ)⟫_ℂ = ⟪π p (π p (π a' ζ)), π a' ζ⟫_ℂ := (hadj _ _).symm
        _ = ⟪π (star a') (π p (π a' ζ)), ζ⟫_ℂ := by
            rw [hpp, map_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪π (star a') (π p (π a' ζ)), π p ζ⟫_ℂ := by rw [← hadj, hfix _ h1]
        _ = 0 := by rw [hζ, inner_zero_right]
    exact inner_self_eq_zero.1 h2
  have hfinal : π (p * a') = π (a' * p) := by
    ext ξ
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    have h1 : π p (π a' (π p ξ)) = π a' (π p ξ) :=
      hfix _ (hinv a' ha _ (by rw [← hrange]; exact ⟨ξ, rfl⟩))
    have h2 : π p (π a' (ξ - π p ξ)) = 0 := hker _ (by rw [map_sub, hpp, sub_self])
    rw [map_sub, map_sub, h1, sub_eq_zero] at h2
    exact h2
  have h4 := congrArg Subtype.val (hinj hfinal)
  rw [← hpq]
  exact h4

/-- **The Jones projection implements the conditional expectation.** Let `q` be the Jones
projection of `A₀ ⊆ A₁` for a trace `tr`. If `y` in `A₀` is the value at `x` of the conditional
expectation that preserves the trace, that is, `tr (y * z) = tr (x * z)` for all `z` in `A₀`,
then `q * x * q = y * q`. -/
theorem mul_mul_eq_of_isJonesProjection (h : IsJonesProjection A₀ A₁ q tr) (h01 : A₀ ≤ A₁)
    (htr : ∀ a ∈ A₁, ∀ b ∈ A₁, tr (a * b) = tr (b * a)) {x y : B} (hx : x ∈ A₁) (hy : y ∈ A₀)
    (hyz : ∀ z ∈ A₀, tr (y * z) = tr (x * z)) : q * x * q = y * q := by
  obtain ⟨K, _, _, _, π, Ω, hinj, hΩ, -, p, hp, hpq, hrange⟩ := h
  have hsub : ∀ a ∈ A₁, a ∈ StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q}) := fun a ha =>
    StarAlgebra.subset_adjoin ℂ _ (Or.inl ha)
  have hpp : ∀ ξ, π p (π p ξ) = π p ξ := fun ξ => by
    rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  have hinner : ∀ (b c : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q})),
      ⟪π b Ω, π c Ω⟫_ℂ = ⟪Ω, π (star b * c) Ω⟫_ℂ := by
    intro b c
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  -- vectors of `A₀` are fixed by the projection
  have hfix : ∀ b : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q}), (b : B) ∈ A₀ →
      π p (π b Ω) = π b Ω := by
    intro b hb
    obtain ⟨η, hη⟩ : π b Ω ∈ Set.range (π p) := by
      rw [hrange]
      exact subset_closure ⟨b, rfl, hb⟩
    rw [← hη, hpp]
  -- vectors orthogonal to the vectors of `A₀` are killed by the projection
  have hker : ∀ v : K, (∀ b : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q}), (b : B) ∈ A₀ →
      ⟪π b Ω, v⟫_ℂ = 0) → π p v = 0 := by
    intro v hv
    have h1 : ∀ w ∈ closure {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ A₀}, ⟪w, v⟫_ℂ = 0 := by
      intro w hw
      refine closure_minimal ?_
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hw
      rintro _ ⟨b, rfl, hb⟩
      exact hv b hb
    have h2 : ⟪π p v, v⟫_ℂ = 0 := h1 _ (by rw [← hrange]; exact ⟨v, rfl⟩)
    have h3 : ⟪π p v, π p v⟫_ℂ = ⟪π p v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hp.isSelfAdjoint.star_eq, hpp]
    exact inner_self_eq_zero.1 (h3.trans h2)
  set x' : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q}) := ⟨x, hsub x hx⟩ with hx'
  set y' : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q}) := ⟨y, hsub y (h01 hy)⟩ with hy'
  have key : ∀ η ∈ closure {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ A₀}, π p (π x' η) = π y' η := by
    intro η hη
    refine closure_minimal ?_
      (isClosed_eq ((π p).continuous.comp (π x').continuous) (π y').continuous) hη
    rintro _ ⟨a, rfl, ha⟩
    have ha1 : (a : B) ∈ A₁ := h01 ha
    have h1 : π p (π (y' * a) Ω) = π (y' * a) Ω := hfix _ (mul_mem hy ha)
    have h2 : π p (π ((x' - y') * a) Ω) = 0 := hker _ fun b hb => by
      have hb1 : (b : B) ∈ A₁ := h01 hb
      have hmem : ((star b * ((x' - y') * a) : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {q})) : B)
          ∈ A₁ := mul_mem (star_mem hb1) (mul_mem (sub_mem hx (h01 hy)) ha1)
      rw [hinner, hΩ _ hmem]
      show tr (star (b : B) * ((x - y) * a)) = 0
      rw [htr _ (star_mem hb1) _ (mul_mem (sub_mem hx (h01 hy)) ha1), mul_assoc, sub_mul,
        map_sub, hyz _ (mul_mem ha (star_mem hb)), sub_self]
    show π p (π x' (π a Ω)) = π y' (π a Ω)
    have h3 : π x' (π a Ω) = π ((x' - y') * a) Ω + π (y' * a) Ω := by
      rw [← add_apply, ← map_add, ← add_mul, sub_add_cancel, map_mul,
        mul_apply_eq_comp]
    rw [h3, map_add, h2, h1, zero_add, map_mul, mul_apply_eq_comp]
  have hfinal : π (p * x' * p) = π (y' * p) := by
    ext ξ
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
    exact key (π p ξ) (by rw [← hrange]; exact ⟨ξ, rfl⟩)
  have h4 := congrArg Subtype.val (hinj hfinal)
  rw [← hpq]
  exact h4

/-- **A trace with a Jones projection is strictly positive.** If `q` is the Jones projection of
`A₀ ⊆ A₁` for `tr`, and `tr` is tracial on `A₁`, then `tr (star x * x)` is a positive real number
for every nonzero `x` in `A₁`: the vector `Ω` of `L²(A₁, tr)` is separating. -/
theorem tr_star_mul_self_pos_of_isJonesProjection (h : IsJonesProjection A₀ A₁ q tr)
    (htr : ∀ x ∈ A₁, ∀ y ∈ A₁, tr (x * y) = tr (y * x)) {x : B} (hx : x ∈ A₁) (hx0 : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r :=
  h.exists_tr_star_mul_self_pos htr hx hx0

end JonesProjection

/-! ### The Jones tower of a subfactor -/

section Subfactor

open VonNeumannAlgebra MatrixAmplification JonesAmplification

open scoped TensorProduct ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **The algebraic characterisation of the Jones tower.** Let `T 1` be a trace-preserving copy
of `M` carrying `N` onto `T 0`, for a finite-index inclusion `N ⊆ M` of factors of type II₁.
Then `T`, `e`, `tr` form the Jones tower of `N ⊆ M` exactly when `tr` is a normalised trace on
every level, strictly positive on `star x * x` for `x ≠ 0`; the `e (k + 1)` are self-adjoint
idempotents, with `e 0 = 0`; `e (k + 1) * x * e (k + 1) = E x * e (k + 1)` for `x` in
`T (k + 1)`, where `E x` in `T k` has the traces of `x` against `T k`; `T (k + 2)` is the linear
span of the products `x * e (k + 1) * y` with `x`, `y` in `T (k + 1)`; and
`tr (x * e (k + 1)) = tr (e 1) * tr x` for `x` in `T (k + 1)`. -/
theorem isJonesTower_iff :
    IsJonesTower N M T e tr ↔ N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ ∧
      ((∀ k, T k ≤ T (k + 1)) ∧ tr 1 = 1 ∧
        (∀ k, ∀ x ∈ T k, ∀ y ∈ T k, tr (x * y) = tr (y * x)) ∧
        (∀ k, ∀ x ∈ T k, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) ∧
        e 0 = 0 ∧ (∀ k, IsStarProjection (e (k + 1))) ∧
        (∀ k, ∀ x ∈ T (k + 1), ∃ y ∈ T k,
          (∀ z ∈ T k, tr (y * z) = tr (x * z)) ∧ e (k + 1) * x * e (k + 1) = y * e (k + 1)) ∧
        (∀ k, Submodule.span ℂ {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} =
          (T (k + 2)).toSubalgebra.toSubmodule) ∧
        ∀ k, ∀ x ∈ T (k + 1), tr (x * e (k + 1)) = tr (e 1) * tr x) ∧
      ∃ ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1,
        (∀ x : M.toStarSubalgebra, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N) ∧
          ∀ τ : (H →L[ℂ] H) → ℂ, M.IsTrace τ → ∀ x : M.toStarSubalgebra, tr (ι x) = τ x :=
  ⟨fun h => ⟨h.isIIOneFactor_fst, h.isIIOneFactor_snd, h.le, h.index_ne_top, h.isAlgebraic,
    h.exists_equiv⟩,
    fun ⟨hN, hM, hNM, hidx, ha, hι⟩ => isJonesTower_of_isAlgebraicJonesTower hN hM hNM hidx ha hι⟩

/-! ### The trace and the levels -/

/-- The trace of a Jones tower is normalised. -/
theorem tr_one_of_isJonesTower (h : IsJonesTower N M T e tr) : tr 1 = 1 :=
  h.isAlgebraic.tr_one

/-- **The trace of a Jones tower is positive and faithful on every level**: `tr (star x * x)` is
a positive real number for every nonzero `x` in `T k`. -/
theorem tr_star_mul_self_pos_of_isJonesTower (h : IsJonesTower N M T e tr) {k : ℕ} {x : B}
    (hx : x ∈ T k) (hx0 : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r :=
  h.isAlgebraic.tr_star_mul_self_pos k x hx hx0

/-- The levels of a Jones tower increase: `T i ⊆ T j` for `i ≤ j`. -/
theorem level_le_of_isJonesTower (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j) :
    T i ≤ T j :=
  h.isAlgebraic.mono_le hij

/-- The Jones projection `e (k + 1)` lies in the level `T (k + 2)`, and it is not zero. -/
theorem e_mem_level_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) :
    e (k + 1) ∈ T (k + 2) ∧ e (k + 1) ≠ 0 :=
  ⟨h.isAlgebraic.e_mem k, h.isAlgebraic.e_ne_zero k⟩

/-! ### The Jones projections -/

/-- **The Jones projections are projections** (Banica, Theorem 13.10 (1)). -/
theorem isStarProjection_e_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) :
    IsStarProjection (e (k + 1)) :=
  h.isAlgebraic.e_isStarProjection k

/-- **Distant Jones projections commute** (Banica, Theorem 13.10 (2)): `e i * e j = e j * e i`
when `j - i ≥ 2`. -/
theorem e_mul_comm_of_isJonesTower (h : IsJonesTower N M T e tr) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i + 2 ≤ j) : e i * e j = e j * e i :=
  h.isAlgebraic.e_mul_comm hi hij

/-- **The Jones projections lie in the relative commutants** (Banica, Theorem 14.1): the Jones
projection `e (k + 1)` commutes with every level `T i`, `i ≤ k`. In particular all the Jones
projections commute with `T 0`, so `e 1, …, e (k + 1)` lie in the relative commutant
`(T 0)' ∩ T (k + 2)`. -/
theorem e_mul_eq_mul_e_of_isJonesTower (h : IsJonesTower N M T e tr) {i k : ℕ} (hik : i ≤ k)
    {x : B} (hx : x ∈ T i) : e (k + 1) * x = x * e (k + 1) :=
  h.isAlgebraic.e_commute_of_le hik hx

/-- **The Jones projections in the relative commutants** (Banica, Theorem 14.1, `TL_N ⊂ P`):
the Jones projections `e 1, …, e (k + 1)` lie in the relative commutant `(T 0)' ∩ T (k + 2)`. -/
theorem e_mem_relativeCommutant_of_isJonesTower (h : IsJonesTower N M T e tr) {i k : ℕ}
    (hik : i ≤ k) : e (i + 1) ∈ T (k + 2) ∧ ∀ x ∈ T 0, e (i + 1) * x = x * e (i + 1) :=
  ⟨h.isAlgebraic.mono_le (by omega) (h.isAlgebraic.e_mem i),
    fun _ hx => h.isAlgebraic.e_commute_of_le (Nat.zero_le i) hx⟩

/-- **The index formula.** In the Jones tower of `N ⊆ M` the trace of the first Jones projection
is the inverse of the index: `[M : N] = (tr (e 1))⁻¹`. -/
theorem jonesIndex_eq (h : IsJonesTower N M T e tr) :
    jonesIndex N M = ENNReal.ofReal ((tr (e 1)).re)⁻¹ :=
  h.jonesIndex_eq

/-- In the Jones tower of `N ⊆ M` every Jones projection has trace `[M : N]⁻¹`. -/
theorem tr_e_eq_inv_jonesIndex (h : IsJonesTower N M T e tr) (k : ℕ) :
    tr (e (k + 1)) = ((jonesIndex N M).toReal⁻¹ : ℝ) := by
  obtain ⟨r, hr, hr'⟩ := h.isAlgebraic.exists_tau_pos
  rw [h.isAlgebraic.tr_e k, jonesIndex_eq h, hr', Complex.ofReal_re,
    ENNReal.toReal_ofReal (inv_nonneg.2 hr.le), inv_inv]

/-- The Markov property with the index: `tr (x * e (k + 1)) = [M : N]⁻¹ * tr x` for `x` in
`T (k + 1)`. -/
theorem tr_mul_e_eq (h : IsJonesTower N M T e tr) (k : ℕ) {x : B} (hx : x ∈ T (k + 1)) :
    tr (x * e (k + 1)) = ((jonesIndex N M).toReal⁻¹ : ℝ) * tr x := by
  rw [h.isAlgebraic.markov k x hx, tr_e_eq_inv_jonesIndex h 0]

/-- The Markov property on the words in the Jones projections (Banica, Theorem 13.10 (4)):
`tr (w * e (n + 1)) = [M : N]⁻¹ * tr w` for every `w` in the algebra generated by
`e 1, …, e n`. -/
theorem tr_mul_e_eq_of_mem_adjoin (h : IsJonesTower N M T e tr) (n : ℕ) {w : B}
    (hw : w ∈ Algebra.adjoin ℂ (e '' Set.Icc 1 n)) :
    tr (w * e (n + 1)) = ((jonesIndex N M).toReal⁻¹ : ℝ) * tr w := by
  refine tr_mul_e_eq h n ?_
  have hle : Algebra.adjoin ℂ (e '' Set.Icc 1 n) ≤ (T (n + 1)).toSubalgebra :=
    Algebra.adjoin_le (by
      rintro _ ⟨j, ⟨hj1, hjn⟩, rfl⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      exact h.isAlgebraic.e_mem_of_le (by omega))
  exact hle hw

/-- The Temperley-Lieb relations with the index:
`[M : N] • (e (k + 1) * e (k + 2) * e (k + 1)) = e (k + 1)` and
`[M : N] • (e (k + 2) * e (k + 1) * e (k + 2)) = e (k + 2)`. -/
theorem jonesIndex_smul_e_mul_e_mul_e (h : IsJonesTower N M T e tr) (k : ℕ) :
    ((jonesIndex N M).toReal : ℂ) • (e (k + 1) * e (k + 2) * e (k + 1)) = e (k + 1) ∧
    ((jonesIndex N M).toReal : ℂ) • (e (k + 2) * e (k + 1) * e (k + 2)) = e (k + 2) := by
  have h1 : ((jonesIndex N M).toReal : ℂ) * tr (e 1) = 1 := by
    have h0 : tr (e 1) ≠ 0 := h.isAlgebraic.tau_ne_zero
    rw [tr_e_eq_inv_jonesIndex h 0, Complex.ofReal_inv] at h0 ⊢
    exact mul_inv_cancel₀ fun hx => h0 (by rw [hx, inv_zero])
  rw [h.isAlgebraic.e_mul_e_succ_mul_e k, h.isAlgebraic.e_succ_mul_e_mul_e_succ k, smul_smul,
    smul_smul, h1, one_smul, one_smul]
  exact ⟨rfl, rfl⟩

/-- **The rescaled Jones projections** (Jones, (4.1.8)): in a Jones tower of `N ⊆ M` let
`δ ^ 2 = [M : N]`. Then the elements `E i = δ • e i` satisfy `E i * E i = δ • E i`,
`E i * E (i + 1) * E i = E i` and `E (i + 1) * E i * E (i + 1) = E (i + 1)` for every `i ≥ 1`. -/
theorem smul_e_mul_smul_e_of_isJonesTower (h : IsJonesTower N M T e tr) {δ : ℝ}
    (hδ : δ ^ 2 = (jonesIndex N M).toReal) (k : ℕ) :
    ((δ : ℂ) • e (k + 1)) * ((δ : ℂ) • e (k + 1)) = (δ : ℂ) • ((δ : ℂ) • e (k + 1)) ∧
    ((δ : ℂ) • e (k + 1)) * ((δ : ℂ) • e (k + 2)) * ((δ : ℂ) • e (k + 1)) =
      (δ : ℂ) • e (k + 1) ∧
    ((δ : ℂ) • e (k + 2)) * ((δ : ℂ) • e (k + 1)) * ((δ : ℂ) • e (k + 2)) =
      (δ : ℂ) • e (k + 2) := by
  have ha := h.isAlgebraic
  have hd : (δ : ℂ) * δ * tr (e 1) = 1 := by
    have h0 : tr (e 1) ≠ 0 := ha.tau_ne_zero
    rw [tr_e_eq_inv_jonesIndex h 0] at h0 ⊢
    have h2 : (jonesIndex N M).toReal ≠ 0 := fun hx => h0 (by rw [hx, inv_zero]; rfl)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, hδ, mul_inv_cancel₀ h2]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, (ha.e_isStarProjection k).isIdempotentElem.eq, mul_smul]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, ha.e_mul_e_succ_mul_e k, smul_smul,
      show (δ : ℂ) * δ * δ * tr (e 1) = δ * (δ * δ * tr (e 1)) by ring, hd, mul_one]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, ha.e_succ_mul_e_mul_e_succ k, smul_smul,
      show (δ : ℂ) * δ * δ * tr (e 1) = δ * (δ * δ * tr (e 1)) by ring, hd, mul_one]

/-! ### The basic construction -/

/-- **The Jones projection produces the conditional expectation** (Banica, Definition 13.5):
`e x e = E(x) e` for `x` in `T (k + 1)`, whenever `y = E(x)` is an element of `T k` with
`tr (y * z) = tr (x * z)` for all `z` in `T k`. The proof uses only that `e (k + 1)` is the
projection of `L²(T (k + 1))` onto `L²(T k)`. -/
theorem e_mul_mul_e_eq_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) {x y : B}
    (hx : x ∈ T (k + 1)) (hy : y ∈ T k) (hyz : ∀ z ∈ T k, tr (y * z) = tr (x * z)) :
    e (k + 1) * x * e (k + 1) = y * e (k + 1) :=
  mul_mul_eq_of_isJonesProjection (h.isJonesProjection k) (h.level_le_succ k)
    (fun _ hx _ hy => h.tr_mul_comm_of_mem hx hy) hx hy hyz

/-- **The conditional expectation of a level onto the level below** (Banica, Definition 13.5):
for `x` in `T (k + 1)` the element `y = E(x)` of `T k` with `tr (y * z) = tr (x * z)` for all
`z` in `T k` exists, is unique, and `e (k + 1) * x * e (k + 1) = y * e (k + 1)`. -/
theorem existsUnique_e_mul_mul_e_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) {x : B}
    (hx : x ∈ T (k + 1)) :
    ∃! y, y ∈ T k ∧ (∀ z ∈ T k, tr (y * z) = tr (x * z)) ∧
      e (k + 1) * x * e (k + 1) = y * e (k + 1) := by
  obtain ⟨y, hy, hyz, hye⟩ := h.isAlgebraic.e_mul_mul_e k x hx
  refine ⟨y, ⟨hy, hyz, hye⟩, fun y' hy' => ?_⟩
  exact h.isAlgebraic.eq_of_tr_mul_eq hy'.1 hy fun z hz => by rw [hy'.2.1 z hz, hyz z hz]

/-- **A level is the commutant of the Jones projection in the next level** (Banica,
Proposition 13.6, `A = B ∩ {e}'`): an element `x` of `T (k + 1)` lies in `T k` exactly when it
commutes with `e (k + 1)`. -/
theorem mem_level_iff_commute_e_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) {x : B}
    (hx : x ∈ T (k + 1)) : x ∈ T k ↔ e (k + 1) * x = x * e (k + 1) :=
  h.isAlgebraic.mem_iff_commute_e k hx

/-- **Each level is spanned by the products `x * e * y`** (Banica, Theorem 13.8 (2),
`C = B e B`): `T (k + 2)`, the star-algebra generated by `T (k + 1)` and `e (k + 1)`, is the
linear span of the products `x * e (k + 1) * y` with `x`, `y` in `T (k + 1)`. -/
theorem span_eq_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) :
    Submodule.span ℂ {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} =
      (T (k + 2)).toSubalgebra.toSubmodule :=
  h.isAlgebraic.span_eq k

/-- **The compression of the next level by the Jones projection** (Banica, Theorem 13.8 (5),
`e C e = A e`): the elements `e (k + 1) * c * e (k + 1)` with `c` in `T (k + 2)` are the
elements `a * e (k + 1)` with `a` in `T k`. -/
theorem e_mul_level_mul_e_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) (z : B) :
    (∃ c ∈ T (k + 2), z = e (k + 1) * c * e (k + 1)) ↔ ∃ a ∈ T k, z = a * e (k + 1) := by
  have ha := h.isAlgebraic
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact BasicConstruction.exists_e_mul_mul_e_eq (ha.mono k) (ha.tr_star_mul_self_pos k)
      (ha.e_isStarProjection k) (ha.e_mul_mul_e k) (ha.span_eq k) hc
  · rintro ⟨a, haT, rfl⟩
    refine ⟨a, ha.mono_le (by omega) haT, ?_⟩
    rw [ha.e_commute k haT, mul_assoc, (ha.e_isStarProjection k).isIdempotentElem.eq]

/-- **Every level of a Jones tower has trivial centre**, as a factor has (Banica,
Theorem 13.8 (3), at every level): an element of `T k` that commutes with `T k` is a scalar. -/
theorem exists_eq_algebraMap_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) {z : B}
    (hz : z ∈ T k) (hzc : ∀ w ∈ T k, z * w = w * z) : ∃ a : ℂ, z = algebraMap ℂ B a := by
  obtain ⟨ι, hι, -⟩ := h.exists_equiv
  have hscal : ∀ c : ℂ, ((ι (algebraMap ℂ M.toStarSubalgebra c) : T 1) : B) = algebraMap ℂ B c :=
    fun c => by rw [AlgHomClass.commutes]; rfl
  have h1 : ∀ z ∈ T 1, (∀ w ∈ T 1, z * w = w * z) → ∃ a : ℂ, z = algebraMap ℂ B a := by
    intro z hz hzc
    have hx : ((ι.symm ⟨z, hz⟩ : M.toStarSubalgebra) : H →L[ℂ] H) ∈ M.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg
      have h2 := hzc (ι ⟨g, hg⟩) (ι ⟨g, hg⟩).2
      have h3 : ι (ι.symm ⟨z, hz⟩ * ⟨g, hg⟩) = ι (⟨g, hg⟩ * ι.symm ⟨z, hz⟩) := by
        rw [map_mul, map_mul, ι.apply_symm_apply]
        exact Subtype.ext h2
      exact (congrArg Subtype.val (ι.injective h3)).symm
    obtain ⟨c, hc⟩ := h.isIIOneFactor_snd.1 _ (ι.symm ⟨z, hz⟩).2 hx
    refine ⟨c, ?_⟩
    have h4 : ι.symm ⟨z, hz⟩ = algebraMap ℂ M.toStarSubalgebra c := Subtype.ext (by
      rw [hc]; rfl)
    rw [← hscal c, ← h4, ι.apply_symm_apply]
  have h0 : ∀ z ∈ T 0, (∀ w ∈ T 0, z * w = w * z) → ∃ a : ℂ, z = algebraMap ℂ B a := by
    intro z hz hzc
    have hz1 : z ∈ T 1 := h.level_le_succ 0 hz
    have hxN : ((ι.symm ⟨z, hz1⟩ : M.toStarSubalgebra) : H →L[ℂ] H) ∈ N := by
      refine (hι _).1 ?_
      rw [ι.apply_symm_apply]
      exact hz
    have hx : ((ι.symm ⟨z, hz1⟩ : M.toStarSubalgebra) : H →L[ℂ] H) ∈ N.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg
      have h2 := hzc (ι ⟨g, h.le hg⟩) ((hι ⟨g, h.le hg⟩).2 hg)
      have h3 : ι (ι.symm ⟨z, hz1⟩ * ⟨g, h.le hg⟩) = ι (⟨g, h.le hg⟩ * ι.symm ⟨z, hz1⟩) := by
        rw [map_mul, map_mul, ι.apply_symm_apply]
        exact Subtype.ext h2
      exact (congrArg Subtype.val (ι.injective h3)).symm
    obtain ⟨c, hc⟩ := h.isIIOneFactor_fst.1 _ hxN hx
    refine ⟨c, ?_⟩
    have h4 : ι.symm ⟨z, hz1⟩ = algebraMap ℂ M.toStarSubalgebra c := Subtype.ext (by
      rw [hc]; rfl)
    rw [← hscal c, ← h4, ι.apply_symm_apply]
  have key : ∀ k, (∀ z ∈ T k, (∀ w ∈ T k, z * w = w * z) → ∃ a : ℂ, z = algebraMap ℂ B a) ∧
      ∀ z ∈ T (k + 1), (∀ w ∈ T (k + 1), z * w = w * z) → ∃ a : ℂ, z = algebraMap ℂ B a := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      have ha := h.isAlgebraic
      exact ⟨ih.2, fun z hz hzc => BasicConstruction.exists_eq_algebraMap_of_central
        (ha.tr_star_mul_self_pos (k + 1)) (ha.mono k) (ha.e_isStarProjection k) (ha.e_mul_mul_e k)
        (ha.span_eq k) (ha.markov k) ha.tau_ne_zero ih.1 hz hzc⟩
  exact (key k).1 z hz hzc

/-- **A basis of `M` over `N` in the tower** (Jones, (4.1.1), (4.1.2) and (4.1.8)): in the Jones
tower of `N ⊆ M` there is a finite family `b` in the level `T 1` with
`∑ i, b i * e 1 * star (b i) = 1`; then `∑ i, b i * star (b i) = [M : N]`, and the family
`b i * e 1` is such a basis of the next level for the rescaled projection:
`[M : N] • ∑ i, (b i * e 1) * e 2 * star (b i * e 1) = 1`. -/
theorem exists_sum_mul_e_mul_star_eq_one_of_isJonesTower (h : IsJonesTower N M T e tr) :
    ∃ (n : ℕ) (b : Fin n → B), (∀ i, b i ∈ T 1) ∧ ∑ i, b i * e 1 * star (b i) = 1 ∧
      ∑ i, b i * star (b i) = ((jonesIndex N M).toReal : ℂ) • (1 : B) ∧
      ((jonesIndex N M).toReal : ℂ) • ∑ i, b i * e 1 * e 2 * star (b i * e 1) = 1 := by
  have ha := h.isAlgebraic
  obtain ⟨ι, hι0, hιtr⟩ := h.exists_equiv
  obtain ⟨τ, hτ⟩ := h.isIIOneFactor_snd.2.2
  have hNM := h.le
  obtain ⟨n, u, hu, hbasis⟩ :=
    exists_isQuasiBasis_of_jonesIndex_ne_top h.isIIOneFactor_snd.1 hNM hτ h.index_ne_top
  have hEN : ∀ x ∈ M, traceExpectation N τ x ∈ N := fun x hx =>
    hτ.traceExpectation_mem hNM hx
  have hEM : ∀ x ∈ M, traceExpectation N τ x ∈ M := fun x hx => hNM (hEN x hx)
  -- the expectation, transported to the tower
  classical
  let F : B → B := fun y => if hy : y ∈ T 1 then
    (ι ⟨traceExpectation N τ (ι.symm ⟨y, hy⟩ : M.toStarSubalgebra),
      hEM _ (ι.symm ⟨y, hy⟩).2⟩ : B) else 0
  have hFι : ∀ x : M.toStarSubalgebra,
      F (ι x : B) = (ι ⟨traceExpectation N τ x, hEM _ x.2⟩ : B) := fun x => by
    simp only [F, dif_pos (ι x).2, Subtype.coe_eta, ι.symm_apply_apply]
  have hsurj : ∀ y ∈ T 1, ∃ x : M.toStarSubalgebra, (ι x : B) = y := fun y hy =>
    ⟨ι.symm ⟨y, hy⟩, by rw [ι.apply_symm_apply]⟩
  have hmul : ∀ a b : M.toStarSubalgebra, tr ((ι a : B) * (ι b : B)) =
      τ ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) := fun a b => by
    have h2 := hιtr τ hτ (a * b)
    rw [map_mul] at h2
    exact h2
  let b : Fin n → B := fun i => (ι ⟨u i, hu i⟩ : B)
  have hb : ∀ i, b i ∈ T 1 := fun i => (ι ⟨u i, hu i⟩).2
  have hF : ∀ y ∈ T (0 + 1), F y ∈ T 0 := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hFι]
    exact (hι0 _).2 (hEN _ x.2)
  have hFtr : ∀ y ∈ T (0 + 1), ∀ z ∈ T 0, tr (F y * z) = tr (y * z) := by
    intro y hy z hz
    obtain ⟨x, rfl⟩ := hsurj y hy
    obtain ⟨w, rfl⟩ := hsurj z (ha.mono 0 hz)
    have hwN : (w : H →L[ℂ] H) ∈ N := (hι0 w).1 hz
    rw [hFι, hmul, hmul]
    exact hτ.traceExpectation_mul hNM x.2 hwN
  have hbas : ∀ y ∈ T (0 + 1), ∑ i, b i * F (star (b i) * y) = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y hy
    have h3 : ∀ i, b i * F (star (b i) * (ι x : B)) =
        (ι (⟨u i, hu i⟩ * ⟨traceExpectation N τ (star (u i) * x),
          hEM _ (mul_mem (star_mem (hu i)) x.2)⟩ : M.toStarSubalgebra) : B) := fun i => by
      have h4 : star (b i) * (ι x : B) =
          (ι (star (⟨u i, hu i⟩ : M.toStarSubalgebra) * x) : B) := by
        rw [map_mul, map_star]; rfl
      rw [h4, hFι, map_mul]
      rfl
    have h5 : (∑ i, (⟨u i, hu i⟩ * ⟨traceExpectation N τ (star (u i) * x),
        hEM _ (mul_mem (star_mem (hu i)) x.2)⟩ : M.toStarSubalgebra)) = x := by
      rw [← Subtype.coe_inj]
      simpa using hbasis x x.2
    simp_rw [h3]
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum, h5]
  have h1 : ∑ i, b i * e 1 * star (b i) = 1 := ha.sum_mul_e_mul_star_eq_one 0 hb hF hFtr hbas
  have h2 : tr (e 1) • ∑ i, b i * star (b i) = 1 :=
    ha.smul_sum_mul_star_eq_one 0 hb hF hFtr hbas
  have hidx : ((jonesIndex N M).toReal : ℂ) * tr (e 1) = 1 := by
    have h0 : tr (e 1) ≠ 0 := ha.tau_ne_zero
    rw [tr_e_eq_inv_jonesIndex h 0, Complex.ofReal_inv] at h0 ⊢
    exact mul_inv_cancel₀ fun hx => h0 (by rw [hx, inv_zero])
  refine ⟨n, b, hb, h1, ?_, ?_⟩
  · rw [← one_smul ℂ (∑ i, b i * star (b i)), ← hidx, mul_smul, h2]
  · have h7 : ∀ i, b i * e 1 * e 2 * star (b i * e 1) =
        tr (e 1) • (b i * e 1 * star (b i)) := fun i => by
      rw [star_mul, (ha.e_isStarProjection 0).isSelfAdjoint.star_eq,
        show b i * e 1 * e 2 * (e 1 * star (b i)) = b i * (e (0 + 1) * e (0 + 2) * e (0 + 1)) *
          star (b i) by simp only [mul_assoc], ha.e_mul_e_succ_mul_e 0, mul_smul_comm,
        smul_mul_assoc]
    simp_rw [h7]
    rw [← Finset.smul_sum, h1, smul_smul, hidx, one_smul]

/-- **The basis expansions** (Jones, (4.1.4), at every level of a Jones tower): if a finite
family `b` in `T (k + 1)` satisfies `∑ i, b i * e (k + 1) * star (b i) = 1`, then every `x` in
`T (k + 1)` is `∑ i, b i * E (star (b i) * x)` and also `∑ i, E (x * b i) * star (b i)`. Here
`E y` stands for the element of `T k` with `tr (E y * z) = tr (y * z)` for all `z` in `T k`, the
value at `y` of the trace-preserving conditional expectation onto `T k`. -/
theorem sum_mul_expectation_eq_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) {n : ℕ}
    {b : Fin n → B} (hb : ∀ i, b i ∈ T (k + 1)) (h1 : ∑ i, b i * e (k + 1) * star (b i) = 1)
    {x : B} (hx : x ∈ T (k + 1)) {y y' : Fin n → B} (hy : ∀ i, y i ∈ T k)
    (hyx : ∀ i, ∀ z ∈ T k, tr (y i * z) = tr (star (b i) * x * z))
    (hy' : ∀ i, y' i ∈ T k) (hyx' : ∀ i, ∀ z ∈ T k, tr (y' i * z) = tr (x * b i * z)) :
    ∑ i, b i * y i = x ∧ ∑ i, y' i * star (b i) = x := by
  have ha := h.isAlgebraic
  exact ⟨sum_mul_eq_of_sum_eq_one (ha.tr_star_mul_self_pos (k + 1)) (ha.mono k)
      (ha.e_mul_mul_e k) (ha.markov k) ha.tau_ne_zero hb (fun i => star_mem (hb i)) h1 hx hy hyx,
    sum_mul_eq_of_sum_eq_one' (ha.tr_star_mul_self_pos (k + 1)) (ha.mono k)
      (ha.e_isStarProjection k) (ha.e_mul_mul_e k) (ha.markov k) ha.tau_ne_zero hb
      (fun i => star_mem (hb i)) h1 hx hy' hyx'⟩

/-- **Finite index at every level**: each level `T (k + 1)` of a Jones tower is finitely
generated as a module over `T k`. -/
theorem exists_forall_eq_sum_mul_of_isJonesTower (h : IsJonesTower N M T e tr) (k : ℕ) :
    ∃ (n : ℕ) (a : Fin n → B), (∀ i, a i ∈ T (k + 1)) ∧
      ∀ x ∈ T (k + 1), ∃ y : Fin n → B, (∀ i, y i ∈ T k) ∧ x = ∑ i, a i * y i := by
  have ha := h.isAlgebraic
  exact BasicConstruction.exists_forall_eq_sum_mul (ha.tr_star_mul_self_pos (k + 1)) (ha.mono k)
    (ha.e_mul_mul_e k) (ha.span_eq k) (ha.markov k) ha.tau_ne_zero

/-! ### Uniqueness -/

section Uniqueness

variable {B' : Type*} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
  {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}

/-- **The Jones tower of a subfactor is unique.** Two Jones towers of the same inclusion `N ⊆ M`
are isomorphic at every level, by trace-preserving isomorphisms that carry Jones projections to
Jones projections and levels onto levels. -/
theorem exists_starAlgEquiv_of_isJonesTower (h : IsJonesTower N M T e tr)
    (h' : IsJonesTower N M T' e' tr') (k : ℕ) :
    ∃ Θ : T (k + 1) ≃⋆ₐ[ℂ] T' (k + 1),
      (∀ j, j < k → ∀ hj : e (j + 1) ∈ T (k + 1), (Θ ⟨e (j + 1), hj⟩ : B') = e' (j + 1)) ∧
      (∀ j, j ≤ k + 1 → ∀ x : T (k + 1), (Θ x : B') ∈ T' j ↔ (x : B) ∈ T j) ∧
      ∀ x : T (k + 1), tr' (Θ x) = tr x := by
  obtain ⟨ι, hι0, hιtr⟩ := h.exists_equiv
  obtain ⟨ι', hι0', hιtr'⟩ := h'.exists_equiv
  obtain ⟨τ, hτ⟩ := h.isIIOneFactor_snd.2.2
  have h0 : ∀ x : T 1, ((ι.symm.trans ι') x : B') ∈ T' 0 ↔ (x : B) ∈ T 0 := fun x => by
    rw [show (ι.symm.trans ι') x = ι' (ι.symm x) from rfl, hι0', ← hι0, ι.apply_symm_apply]
  have h1 : ∀ x : T 1, tr' ((ι.symm.trans ι') x) = tr x := fun x => by
    rw [show (ι.symm.trans ι') x = ι' (ι.symm x) from rfl, hιtr' τ hτ, ← hιtr τ hτ,
      ι.apply_symm_apply]
  obtain ⟨Θ, -, hΘe, hΘT, hΘtr⟩ :=
    h.isAlgebraic.exists_starAlgEquiv_level h'.isAlgebraic (ι.symm.trans ι') h0 h1 k
  exact ⟨Θ, hΘe, hΘT, hΘtr⟩

/-- Two Jones towers of the same inclusion have the same Markov constant. -/
theorem tau_eq_of_isJonesTower (h : IsJonesTower N M T e tr) (h' : IsJonesTower N M T' e' tr') :
    tr' (e' 1) = tr (e 1) := by
  rw [tr_e_eq_inv_jonesIndex h 0, tr_e_eq_inv_jonesIndex h' 0]

end Uniqueness

/-! ### The tower of index one -/

/-- A Jones tower of index `1`: for a factor `M` of type II₁ on `H`, the constant tower
`M ⊆ M ⊆ M ⊆ ⋯` inside the algebra of all bounded operators on `H`, with every Jones projection
equal to `1` and a linear functional on the bounded operators that restricts to the trace of `M`,
is the Jones tower of the inclusion `M ⊆ M`. -/
theorem isJonesTower_self (hM : M.IsIIOneFactor) :
    ∃ tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
      IsJonesTower M M (fun _ => M.toStarSubalgebra) (fun k => if k = 0 then 0 else 1) tr := by
  obtain ⟨hfac, hinf, τ, hτ⟩ := hM
  obtain ⟨Ξ, hΞ, hΞ0⟩ := hτ.exists_vecSum
  let tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := VonNeumannAlgebra.vecSum Ξ
      map_add' := VonNeumannAlgebra.vecSum_add Ξ
      map_smul' := fun c a => by
        rw [VonNeumannAlgebra.vecSum_smul, RingHom.id_apply, smul_eq_mul] }
  have htr : ∀ x ∈ M, tr x = τ x := fun x hx => (hΞ x hx).symm
  have h1 : tr 1 = 1 := by rw [htr 1 (one_mem M)]; exact hτ.2.1
  have he : ∀ k : ℕ, (if k + 1 = 0 then (0 : H →L[ℂ] H) else 1) = 1 := fun k =>
    if_neg (Nat.succ_ne_zero k)
  refine ⟨tr, isJonesTower_of_isAlgebraicJonesTower ⟨hfac, hinf, τ, hτ⟩ ⟨hfac, hinf, τ, hτ⟩ le_rfl
    ?_ ?_ ?_⟩
  · rw [jonesIndex_self ⟨τ, hτ⟩]
    exact ENNReal.one_ne_top
  · refine ⟨fun _ => le_rfl, h1, fun _ x hx y hy => ?_, fun _ x hx hx0 => ?_, if_pos rfl,
      fun k => ?_, fun k x hx => ⟨x, hx, fun _ _ => rfl, ?_⟩, fun k => ?_, fun k x hx => ?_⟩
    · rw [htr _ (mul_mem hx hy), htr _ (mul_mem hy hx)]
      exact hτ.2.2.1 x hx y hy
    · refine ⟨‖VonNeumannAlgebra.ampApply Ξ x‖ ^ 2, ?_, VonNeumannAlgebra.vecSum_star_mul_self Ξ x⟩
      exact pow_pos (norm_pos_iff.2 fun h0 => hx0 (hΞ0 x hx h0)) 2
    · simp only [he]
      exact IsStarProjection.one _
    · simp only [he, one_mul, mul_one]
    · simp only [he, mul_one]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro z ⟨x, hx, y, hy, rfl⟩
        exact M.toStarSubalgebra.mul_mem hx hy
      · intro z hz
        exact Submodule.subset_span ⟨z, hz, 1, one_mem _, (mul_one z).symm⟩
    · simp only [he, mul_one, one_ne_zero, if_false]
      rw [h1, one_mul]
  · refine ⟨StarAlgEquiv.refl ℂ M.toStarSubalgebra, fun x => ⟨fun _ => x.2, fun _ => x.2⟩,
      fun τ' hτ' x => ?_⟩
    show tr (x : H →L[ℂ] H) = τ' x
    rw [htr _ x.2]
    exact (VonNeumannAlgebra.IsTrace.eq_of_isFactor hfac hτ hτ' x.2).symm

/-- A closed instance: the constant tower over the group von Neumann algebra of the group of all
permutations of the natural numbers is a Jones tower. -/
theorem isJonesTower_groupVN_perm_nat :
    ∃ tr, IsJonesTower (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      (fun _ => (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).toStarSubalgebra)
      (fun k => if k = 0 then 0 else 1) tr :=
  isJonesTower_self GroupVonNeumann.isIIOneFactor_groupVN_perm_nat

/-! ### The tower of a factor in the matrices over it -/

/-- **The Jones tower of a factor in the matrices over it.** For a factor `M₀` of type II₁ with
its diagonal copy `N` in the `n × n` matrices `M` over `M₀`, the tower
`N ⊆ M_n ⊗ N ⊆ M_n ⊗ M_n ⊗ N ⊆ ⋯`, with the Jones projections of the tower of matrix algebras
and the trace `tr ⊗ τ`, is the Jones tower of `N ⊆ M`; its Markov constant is `n⁻²`, and the
index is `n²`. -/
theorem isJonesTower_diagonalAlgebra (n : ℕ) [NeZero n] {M₀ : VonNeumannAlgebra H}
    (hM₀ : M₀.IsIIOneFactor)
    {τ : (PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) → ℂ}
    (hτ : (diagonalAlgebra (Fin n) M₀).IsTrace τ) :
    IsJonesTower (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀)
      (fun k => ampLevel (diagonalAlgebra (Fin n) M₀).toStarSubalgebra (TensorTower.level n k))
      (fun k => TensorTower.jones n k ⊗ₜ[ℂ] (1 : (diagonalAlgebra (Fin n) M₀).toStarSubalgebra))
      (ampTr TensorTower.tr (traceFunctional hτ)) ∧
    ampTr TensorTower.tr (traceFunctional hτ)
      (TensorTower.jones n 1 ⊗ₜ[ℂ] (1 : (diagonalAlgebra (Fin n) M₀).toStarSubalgebra)) =
        (n : ℂ)⁻¹ ^ 2 ∧
    jonesIndex (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀) = (n : ℝ≥0∞) ^ 2 := by
  refine ⟨isJonesTower_unitsCommutant
    (isMatrixUnits_unit (isIsometryFamily_summand (Fin n) H))
    (unit_mem_matrices (isIsometryFamily_summand (Fin n) H) M₀)
    (isIIOneFactor_diagonalAlgebra (Fin n) hM₀) hτ, ?_, ?_⟩
  · rw [ampTr_tmul, traceFunctional_one, mul_one, TensorTower.tr_jones_one]
  · rw [jonesIndex_diagonalAlgebra_matrixAlgebra (Fin n) hM₀.2.2, Fintype.card_fin]

/-- **A Jones tower exists.** For every `n ≥ 1` the group von Neumann algebra of the
permutations of `ℕ`, sitting diagonally in the `n × n` matrices over it, has a Jones tower, with
Markov constant `n⁻²`. -/
theorem exists_isJonesTower_groupVN (n : ℕ) [NeZero n] :
    ∃ tr : TensorTower n ⊗[ℂ] (diagonalAlgebra (Fin n)
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))).toStarSubalgebra →ₗ[ℂ] ℂ,
      IsJonesTower (diagonalAlgebra (Fin n) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
        (matrixAlgebra (Fin n) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
        (fun k => ampLevel _ (TensorTower.level n k))
        (fun k => TensorTower.jones n k ⊗ₜ[ℂ] 1) tr ∧
      tr (TensorTower.jones n 1 ⊗ₜ[ℂ] 1) = (n : ℂ)⁻¹ ^ 2 := by
  have hM₀ := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  obtain ⟨τ, hτ⟩ := (isIIOneFactor_diagonalAlgebra (Fin n) hM₀).2.2
  exact ⟨_, (isJonesTower_diagonalAlgebra n hM₀ hτ).1, (isJonesTower_diagonalAlgebra n hM₀ hτ).2.1⟩

/-- **Jones towers of proper subfactors exist.** For every `n ≥ 1` there are factors `N ⊆ M` of
type II₁ with `[M : N] = n²` and a Jones tower of `N ⊆ M`. -/
theorem exists_isJonesTower_jonesIndex_eq_sq (n : ℕ) (hn : n ≠ 0) :
    ∃ (N M : VonNeumannAlgebra
        (PiLp 2 (fun _ : Fin n => GroupVonNeumann.GroupL2 (Equiv.Perm ℕ))))
      (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ jonesIndex N M = (n : ℝ≥0∞) ^ 2 := by
  have hn' : NeZero n := ⟨hn⟩
  have hM₀ := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  obtain ⟨τ, hτ⟩ := (isIIOneFactor_diagonalAlgebra (Fin n) hM₀).2.2
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _,
    (isJonesTower_diagonalAlgebra n hM₀ hτ).1, (isJonesTower_diagonalAlgebra n hM₀ hτ).2.2⟩

/-- **A Jones tower of a proper subfactor exists**: the two algebras of a Jones tower may
differ, and then so do its first two levels, and the first Jones projection is not the unit. -/
theorem exists_isJonesTower_ne :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ N ≠ M ∧ T 0 ≠ T 1 ∧ e 1 ≠ 1 := by
  obtain ⟨N, M, B, _, _, _, _, T, e, tr, h, hidx⟩ :=
    exists_isJonesTower_jonesIndex_eq_sq 2 two_ne_zero
  have hne : N ≠ M := fun hNM => by
    rw [hNM, jonesIndex_self h.isIIOneFactor_snd.2.2] at hidx
    norm_num at hidx
  obtain ⟨ι, hι, -⟩ := h.exists_equiv
  have h01 : T 0 ≠ T 1 := fun h01 => hne (by
    refine le_antisymm h.le fun x hx => (hι ⟨x, hx⟩).1 ?_
    rw [h01]
    exact (ι ⟨x, hx⟩).2)
  refine ⟨_, inferInstance, inferInstance, inferInstance, N, M, B, inferInstance, inferInstance,
    inferInstance, inferInstance, T, e, tr, h, hne, h01, fun he => h01 ?_⟩
  refine le_antisymm (h.level_le_succ 0) fun x hx => ?_
  obtain ⟨y, hy, -, hye⟩ := h.isAlgebraic.e_mul_mul_e 0 x hx
  rw [he, one_mul, mul_one, mul_one] at hye
  rw [hye]
  exact hy

/-! ### Inclusions without a Jones tower, and towers of the wrong inclusion -/

/-- An inclusion of infinite index has no Jones tower, in any star-algebra. -/
theorem not_isJonesTower_of_jonesIndex_eq_top (h : VonNeumannAlgebra.jonesIndex N M = ⊤) :
    ¬ IsJonesTower N M T e tr :=
  fun hT => hT.index_ne_top h

/-- A concrete inclusion of factors of type II₁ without a Jones tower: the group von Neumann
algebra of the stabiliser of a point in that of the group of all permutations of an infinite
set. -/
theorem not_isJonesTower_groupVN_stabilizer {α : Type*} [Infinite α] (a : α) :
    ¬ IsJonesTower (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm α) a))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm α))) T e tr :=
  not_isJonesTower_of_jonesIndex_eq_top (GroupVonNeumann.jonesIndex_groupVN_stabilizer a).2.2.2

/-- The first Jones projection of a Jones tower is not zero. -/
theorem e_one_ne_zero (h : IsJonesTower N M T e tr) : e 1 ≠ 0 :=
  (e_mem_level_of_isJonesTower h 0).2

/-- The isomorphism of a Jones tower identifies `N` with the level `0`: if the first two levels
coincide, then `N = M`. -/
theorem eq_of_level_zero_eq_level_one (h : IsJonesTower N M T e tr) (h01 : T 0 = T 1) :
    N = M := by
  obtain ⟨ι, hι, -⟩ := h.exists_equiv
  refine le_antisymm h.le fun x hx => ?_
  have h1 : ((ι ⟨x, hx⟩ : T 1) : B) ∈ T 0 := by
    rw [h01]
    exact (ι ⟨x, hx⟩).2
  exact (hι ⟨x, hx⟩).1 h1

/-- The first two levels of a Jones tower coincide exactly when the index is `1`. -/
theorem level_zero_eq_level_one_iff (h : IsJonesTower N M T e tr) :
    T 0 = T 1 ↔ VonNeumannAlgebra.jonesIndex N M = 1 := by
  obtain ⟨τ, hτ⟩ := h.isIIOneFactor_snd.2.2
  constructor
  · intro h01
    have hNM := eq_of_level_zero_eq_level_one h h01
    rw [hNM]
    exact jonesIndex_self ⟨τ, hτ⟩
  · intro hidx
    have hNM : N = M :=
      (jonesIndex_eq_one_iff_of_basis
        (fun _ _ _ _ hM hNM hτ h =>
          VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
        h.isIIOneFactor_fst.1 h.isIIOneFactor_snd.1 h.le hτ).1 hidx
    obtain ⟨ι, hι, -⟩ := h.exists_equiv
    refine le_antisymm (h.level_le_succ 0) fun z hz => ?_
    have h1 := (hι (ι.symm ⟨z, hz⟩)).2 (hNM ▸ (ι.symm ⟨z, hz⟩).2)
    rwa [ι.apply_symm_apply] at h1

/-- The first Jones projection of a Jones tower is `1` exactly when the index is `1`. -/
theorem e_one_eq_one_iff (h : IsJonesTower N M T e tr) :
    e 1 = 1 ↔ VonNeumannAlgebra.jonesIndex N M = 1 := by
  rw [← level_zero_eq_level_one_iff h]
  constructor
  · intro he
    refine le_antisymm (h.level_le_succ 0) fun x hx => ?_
    obtain ⟨y, hy, -, hxy⟩ := h.isAlgebraic.e_mul_mul_e 0 x hx
    rw [he, one_mul, mul_one, mul_one] at hxy
    rw [hxy]
    exact hy
  · intro h01
    exact h.isAlgebraic.e_eq_one_of_eq 0 h01

/-- A constant tower is not the Jones tower of an inclusion of index different from `1`. -/
theorem not_isJonesTower_const (hNM : VonNeumannAlgebra.jonesIndex N M ≠ 1)
    (S : StarSubalgebra ℂ B) : ¬ IsJonesTower N M (fun _ => S) e tr :=
  fun h => hNM ((level_zero_eq_level_one_iff h).1 rfl)

/-- A concrete tower of the wrong inclusion: a factor `M₀` of type II₁ sits in the `n × n`
matrices over it with index `n ^ 2`, so for `n ≥ 2` no constant tower is its Jones tower. -/
theorem not_isJonesTower_const_matrixAlgebra {M₀ : VonNeumannAlgebra H}
    (hM₀ : ∃ τ₀, M₀.IsTrace τ₀) {n : ℕ} (hn : 2 ≤ n) (S : StarSubalgebra ℂ B) :
    ¬ IsJonesTower (MatrixAmplification.diagonalAlgebra (Fin n) M₀)
      (MatrixAmplification.matrixAlgebra (Fin n) M₀) (fun _ => S) e tr := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine not_isJonesTower_const ?_ S
  rw [MatrixAmplification.jonesIndex_diagonalAlgebra_matrixAlgebra (Fin n) hM₀, Fintype.card_fin]
  intro h
  have h2 : ((n ^ 2 : ℕ) : ENNReal) = ((1 : ℕ) : ENNReal) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact h
  have h3 : n ^ 2 = 1 := Nat.cast_injective h2
  nlinarith

/-- No level of a Jones tower is finite-dimensional: the level `0` is a copy of a factor of type
II₁, and it is contained in every level. -/
theorem not_finiteDimensional_level (h : IsJonesTower N M T e tr) (k : ℕ) :
    ¬ FiniteDimensional ℂ (T k) := by
  intro hfd
  obtain ⟨ι, hι, -⟩ := h.exists_equiv
  apply h.isIIOneFactor_fst.2.1
  have hle : T 0 ≤ T k := h.isAlgebraic.mono_le (Nat.zero_le k)
  let f : N.toStarSubalgebra →ₗ[ℂ] T k :=
    { toFun := fun x => ⟨(ι ⟨(x : H →L[ℂ] H), h.le x.2⟩ : B), hle ((hι _).2 x.2)⟩
      map_add' := fun x y => Subtype.ext (by
        show ((ι (⟨(x : H →L[ℂ] H), h.le x.2⟩ + ⟨(y : H →L[ℂ] H), h.le y.2⟩) : T 1) : B) = _
        rw [map_add]
        rfl)
      map_smul' := fun c x => Subtype.ext (by
        show ((ι (c • ⟨(x : H →L[ℂ] H), h.le x.2⟩) : T 1) : B) = _
        rw [map_smul]
        rfl) }
  refine FiniteDimensional.of_injective f fun x y hxy => ?_
  have h1 : ((ι ⟨(x : H →L[ℂ] H), h.le x.2⟩ : T 1) : B) =
      (ι ⟨(y : H →L[ℂ] H), h.le y.2⟩ : T 1) := congrArg (fun z : T k => (z : B)) hxy
  have h2 : (⟨(x : H →L[ℂ] H), h.le x.2⟩ : M.toStarSubalgebra) = ⟨(y : H →L[ℂ] H), h.le y.2⟩ :=
    ι.injective (Subtype.ext h1)
  exact Subtype.ext (congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H)) h2)

/-- **The tower of the Markov inclusion `ℂ ⊆ M_n`** (Banica, Proposition 13.21). The tower
`ℂ ⊆ M_n ⊆ M_n ⊗ M_n ⊆ ⋯` of matrix algebras, with the normalised trace, is built as the tower
of a subfactor is: the levels increase, the trace is tracial on them, each projection
`jones n (k + 1)` is the Jones projection of the level `k` in the level `k + 1`, the orthogonal
projection of the space `L²` of the upper level onto that of the lower one, the level `k + 2`
is generated by the level `k + 1` and its Jones projection, and every Jones projection has
trace `n⁻²`, the inverse of the index `n²` of `ℂ ⊆ M_n`. The levels are finite-dimensional, so
this is the Jones tower of no subfactor (`not_finiteDimensional_level`); tensored with a factor
of type II₁ it is one (`isJonesTower_diagonalAlgebra`; Banica, Theorem 13.22, for the trivial
group). -/
theorem isJonesProjection_tensorTower (n : ℕ) [NeZero n] :
    (∀ k, TensorTower.level n k ≤ TensorTower.level n (k + 1)) ∧
      (∀ k, ∀ x ∈ TensorTower.level n k, ∀ y ∈ TensorTower.level n k,
        TensorTower.tr (x * y) = TensorTower.tr (y * x)) ∧
      TensorTower.jones n 0 = 0 ∧
      (∀ k, IsJonesProjection (TensorTower.level n k) (TensorTower.level n (k + 1))
        (TensorTower.jones n (k + 1)) TensorTower.tr) ∧
      (∀ k, StarAlgebra.adjoin ℂ ((TensorTower.level n (k + 1) : Set (TensorTower n)) ∪
        {TensorTower.jones n (k + 1)}) = TensorTower.level n (k + 1 + 1)) ∧
      (∀ k, TensorTower.tr (TensorTower.jones n (k + 1)) = (n : ℂ)⁻¹ ^ 2) ∧
      ∀ k, FiniteDimensional ℂ (TensorTower.level n k) := by
  have ha := isAlgebraicJonesTower_tensorTower n
  have hfin : ∀ k, FiniteDimensional ℂ (TensorTower.level n k) := fun k => by
    unfold TensorTower.level
    infer_instance
  exact ⟨ha.mono, ha.tr_mul_comm, ha.e_zero,
    fun k => have := hfin (k + 1); ha.isJonesProjection_of_finiteDimensional k,
    fun k => ha.adjoin_eq k, fun k => TensorTower.tr_jones (k + 1) (Nat.succ_le_succ k.zero_le),
    hfin⟩

/-! ### Existence -/

section Existence

universe u

/-- **The Jones tower exists.** Every inclusion `N ⊆ M` of factors of type II₁ of finite index
has a Jones tower, in an algebra of the universe of the Hilbert space. -/
theorem exists_isJonesTower {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (h : jonesIndex N M ≠ ⊤) :
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr :=
  exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM h

/-- **Jones towers of every finite index.** For every real `r` that is a value of the index,
`r = 4 cos² (π / n)` with `n ≥ 3` or `r ≥ 4`, there are factors `N ⊆ M` of type II₁ with
`[M : N] = r` and a Jones tower of `N ⊆ M`; its Jones projections have trace `r⁻¹`. -/
theorem exists_isJonesTower_jonesIndex_eq (r : ℝ)
    (hr : (∃ n : ℕ, 3 ≤ n ∧ r = 4 * Real.cos (Real.pi / n) ^ 2) ∨ 4 ≤ r) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ jonesIndex N M = ENNReal.ofReal r ∧
        ∀ k, tr (e (k + 1)) = (r⁻¹ : ℝ) := by
  have hr0 : 0 ≤ r := by
    rcases hr with ⟨n, -, rfl⟩ | hr
    · positivity
    · linarith
  have hex : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        N ≤ M ∧ jonesIndex N M = ENNReal.ofReal r := by
    rcases hr with ⟨n, hn, rfl⟩ | hr
    · exact exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq.{u} n hn
    · refine PartialTranslation.exists_isIIOneFactor_jonesIndex_eq.{u} (ENNReal.ofReal r) ?_
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact ENNReal.ofReal_le_ofReal hr
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hidx⟩ := hex
  obtain ⟨B, j1, j2, j3, j4, T, e, tr, hT⟩ :=
    exists_isJonesTower hN hM hNM (by rw [hidx]; exact ENNReal.ofReal_ne_top)
  refine ⟨H, i1, i2, i3, N, M, B, j1, j2, j3, j4, T, e, tr, hT, hidx, fun k => ?_⟩
  rw [tr_e_eq_inv_jonesIndex hT k, hidx, ENNReal.toReal_ofReal hr0]

/-! ### The first step is the basic construction on `L²(M)` -/

open scoped InnerProductSpace in
/-- **`L²(M)` and the Jones projection.** A von Neumann algebra `M` with a trace `τ` acts on a
Hilbert space `K` with a cyclic vector `Ω` whose vector state is `τ`; for a von Neumann algebra
`N` the orthogonal projection `p` of `K` onto the closure of `π (N) Ω` is a projection that fixes
the vectors `π x Ω` with `x ∈ N` and kills every vector orthogonal to all of them. -/
theorem exists_standardRepresentation_jonesProjection {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) (N : VonNeumannAlgebra H) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (p : K →L[ℂ] K),
      (∀ x : M.toStarSubalgebra, ⟪Ω, π x Ω⟫_ℂ = τ x) ∧ DenseRange (fun x => π x Ω) ∧
      IsStarProjection p ∧
      (∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → p (π x Ω) = π x Ω) ∧
      ∀ v, (∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → ⟪π x Ω, v⟫_ℂ = 0) → p v = 0 :=
  exists_standardRepresentation hτ N

end Existence

open scoped InnerProductSpace in
/-- **The level `T 2` is the basic construction on `L²(M)`.** Let `T, e, tr` be a Jones tower of
`N ⊆ M` and `τ` the trace of `M`. Let `M` act on a Hilbert space `K` by `π`, with a cyclic
vector `Ω` whose vector state is `τ`, and let `p` be the orthogonal projection onto the closure
of `π (N) Ω`, the Jones projection of `L²(M)` onto `L²(N)`. Then, for an identification `ι` of
`M` with `T 1` that carries `N` onto `T 0` and `τ` to `tr`, the level `T 2` acts faithfully on
`K` by a `*`-homomorphism `Ψ` with `Ψ (ι x) = π x` and `Ψ (e 1) = p`, and the image of `T 2` is
the star-algebra generated by `π (M)` and `p`. -/
theorem exists_starAlgHom_level_two (h : IsJonesTower N M T e tr) {τ : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hΩ : ∀ x : M.toStarSubalgebra, ⟪Ω, π x Ω⟫_ℂ = τ x) (hcyc : DenseRange fun x => π x Ω)
    (p : K →L[ℂ] K)
    (hp1 : ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → p (π x Ω) = π x Ω)
    (hp2 : ∀ v, (∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → ⟪π x Ω, v⟫_ℂ = 0) → p v = 0) :
    ∃ (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1) (Ψ : T 2 →⋆ₐ[ℂ] (K →L[ℂ] K)),
      (∀ x, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N) ∧ (∀ x, tr (ι x) = τ x) ∧
      Function.Injective Ψ ∧ (∀ x (hx : (ι x : B) ∈ T 2), Ψ ⟨ι x, hx⟩ = π x) ∧
      (∀ he : e 1 ∈ T 2, Ψ ⟨e 1, he⟩ = p) ∧
      Ψ.range = StarAlgebra.adjoin ℂ (Set.range π ∪ {p}) :=
  h.exists_starAlgHom_level_two hτ π Ω hΩ hcyc p hp1 hp2

open scoped InnerProductSpace in
/-- **The basic construction on `L²(M)`** (Banica, Definition 13.7, `C = ⟨B, e⟩`). Let
`T, e, tr` be a Jones tower of `N ⊆ M`, with `M` in standard form: a vector `Ω` is cyclic for
`M` and its vector state is the trace `τ` of `M`, so that `H` is `L²(M)`; let `p` be the
orthogonal projection onto the closure of `N Ω`. Then `T 2` acts faithfully on `H` by a
`*`-homomorphism `Ψ` with `Ψ (ι x) = x` for `x` in `M` and `Ψ (e 1) = p`, and the image of `T 2`
is the star-algebra generated by `M` and `p`. -/
theorem exists_starAlgHom_level_two_of_cyclic (h : IsJonesTower N M T e tr)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) (Ω : H) (hΩ : ∀ x ∈ M, ⟪Ω, x Ω⟫_ℂ = τ x)
    (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v}) (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (hpr : Set.range p = closure {v : H | ∃ a ∈ N, a Ω = v}) :
    ∃ (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1) (Ψ : T 2 →⋆ₐ[ℂ] (H →L[ℂ] H)),
      (∀ x, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N) ∧ (∀ x, tr (ι x) = τ x) ∧
      Function.Injective Ψ ∧ (∀ x (hx : (ι x : B) ∈ T 2), Ψ ⟨ι x, hx⟩ = x) ∧
      (∀ he : e 1 ∈ T 2, Ψ ⟨e 1, he⟩ = p) ∧
      (Ψ.range : Set (H →L[ℂ] H)) = StarAlgebra.adjoin ℂ ((M : Set (H →L[ℂ] H)) ∪ {p}) := by
  have hNM := h.le
  obtain rfl := TracialVector.eq_expProj_of_range_eq hp hpr
  obtain ⟨ι, Ψ, hι0, hιtr, hinj, hΨι, hΨe, hrange⟩ := h.exists_starAlgHom_level_two hτ
    M.toStarSubalgebra.subtype Ω (fun x => hΩ x x.2)
    (hcyc.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩)) (TracialVector.expProj N Ω)
    (fun x hx => TracialVector.expProj_apply_of_mem hx)
    (fun v hv => by
      have h1 := TracialVector.expProj_apply_eq (N := N) (Ω := Ω) (v := v) (zero_mem N)
        (fun a ha => by
          rw [zero_apply, inner_zero_left]
          exact (inner_eq_zero_symm.mp (hv ⟨a, hNM ha⟩ ha)).symm)
      rwa [zero_apply] at h1)
  refine ⟨ι, Ψ, hι0, hιtr, hinj, fun x hx => hΨι x hx, hΨe, ?_⟩
  rw [hrange]
  congr 3
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

open scoped InnerProductSpace in
/-- **The Jones projection on `L²(M)` and the commutants** (Banica, Proposition 13.6:
`A = B ∩ {e}'` and `A' = (B' ∪ {e})''` on `L²(B)`). Let `T, e, tr` be a Jones tower of `N ⊆ M`,
with `M` in standard form: a vector `Ω` is cyclic for `M` and its vector state is the trace `τ`
of `M`; let `p` be the orthogonal projection onto the closure of `N Ω`. Then `T 2` acts
faithfully on `H` by a `*`-homomorphism `Ψ` with `Ψ (ι x) = x` for `x` in `M` and
`Ψ (e 1) = p`; an operator of `M` is in `N` exactly when it commutes with `p`; and the commutant
of `N` is the double commutant of the commutant of `M` together with `p`: an operator commutes
with `N` exactly when it commutes with every operator that commutes with the commutant of `M`
and with `p`. -/
theorem exists_starAlgHom_level_two_commutant (h : IsJonesTower N M T e tr)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) (Ω : H) (hΩ : ∀ x ∈ M, ⟪Ω, x Ω⟫_ℂ = τ x)
    (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v}) (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (hpr : Set.range p = closure {v : H | ∃ a ∈ N, a Ω = v}) :
    ∃ (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1) (Ψ : T 2 →⋆ₐ[ℂ] (H →L[ℂ] H)),
      (∀ x, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N) ∧ (∀ x, tr (ι x) = τ x) ∧
      Function.Injective Ψ ∧ (∀ x (hx : (ι x : B) ∈ T 2), Ψ ⟨ι x, hx⟩ = x) ∧
      (∀ he : e 1 ∈ T 2, Ψ ⟨e 1, he⟩ = p) ∧ (∀ x ∈ M, x ∈ N ↔ x * p = p * x) ∧
      ∀ y : H →L[ℂ] H, y ∈ N.commutant ↔
        ∀ z : H →L[ℂ] H, (∀ w ∈ M.commutant, w * z = z * w) → z * p = p * z → z * y = y * z := by
  obtain ⟨ι, Ψ, hι0, hιtr, hinj, hΨι, hΨe, -⟩ :=
    exists_starAlgHom_level_two_of_cyclic h hτ Ω hΩ hcyc p hp hpr
  obtain rfl := TracialVector.eq_expProj_of_range_eq hp hpr
  have hNM := h.le
  have hcyc' : TracialVector.IsCyclic M Ω := hcyc
  have htr' : TracialVector.IsTracial M Ω := fun x hx y hy => by
    rw [hΩ _ (mul_mem hx hy), hΩ _ (mul_mem hy hx), hτ.mul_comm hx hy]
  have hE := hτ.isExpectation_traceExpectation hNM
  have hEΩ : ∀ x ∈ M, ⟪Ω, traceExpectation N τ x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ := fun x hx => by
    rw [hΩ _ (hE.map_mem' hx), hΩ x hx, hτ.traceExpectation_trace hNM hx]
  exact ⟨ι, Ψ, hι0, hιtr, hinj, hΨι, hΨe,
    fun x hx => TracialVector.mem_iff_mul_expProj_comm hcyc' htr' hE hEΩ hx,
    fun y => TracialVector.mem_commutant_iff_forall_commute hcyc' htr' hE hEΩ⟩

open scoped InnerProductSpace in
/-- **The basic construction is `J N' J`** (Banica, Theorem 13.8 (1), `C = J A' J`). Let
`T, e, tr` be a Jones tower of `N ⊆ M`, with `M` in standard form: a vector `Ω` is cyclic for
`M` and its vector state is the trace `τ` of `M`, so that `H` is `L²(M)`; let `p` be the
orthogonal projection onto the closure of `N Ω`. Then `T 2` acts faithfully on `H` by a
`*`-homomorphism `Ψ` with `Ψ (ι x) = x` for `x` in `M` and `Ψ (e 1) = p`, and for the
conjugation `J` of `L²(M)`, the continuous map with `J (x Ω) = x⋆ Ω` for `x` in `M`, the image
of `T 2` is `J N' J`: an operator `S` is in the image exactly when `S = J A J` for an operator
`A` that commutes with `N`. -/
theorem exists_starAlgHom_level_two_range_eq_conj_commutant (h : IsJonesTower N M T e tr)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) (Ω : H) (hΩ : ∀ x ∈ M, ⟪Ω, x Ω⟫_ℂ = τ x)
    (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v}) (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (hpr : Set.range p = closure {v : H | ∃ a ∈ N, a Ω = v}) :
    ∃ (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1) (Ψ : T 2 →⋆ₐ[ℂ] (H →L[ℂ] H)) (J : H → H),
      (∀ x, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N) ∧ (∀ x, tr (ι x) = τ x) ∧
      Function.Injective Ψ ∧ (∀ x (hx : (ι x : B) ∈ T 2), Ψ ⟨ι x, hx⟩ = x) ∧
      (∀ he : e 1 ∈ T 2, Ψ ⟨e 1, he⟩ = p) ∧
      Continuous J ∧ (∀ x ∈ M, J (x Ω) = star x Ω) ∧
      ∀ S : H →L[ℂ] H, S ∈ Ψ.range ↔ ∃ A ∈ N.commutant, ∀ v, S v = J (A (J v)) := by
  obtain ⟨ι, Ψ, hι0, hιtr, hinj, hΨι, hΨe, hrange⟩ :=
    exists_starAlgHom_level_two_of_cyclic h hτ Ω hΩ hcyc p hp hpr
  obtain rfl := TracialVector.eq_expProj_of_range_eq hp hpr
  have hNM := h.le
  have hcyc' : TracialVector.IsCyclic M Ω := hcyc
  have htr' : TracialVector.IsTracial M Ω := fun x hx y hy => by
    rw [hΩ _ (mul_mem hx hy), hΩ _ (mul_mem hy hx), hτ.mul_comm hx hy]
  have hE := hτ.isExpectation_traceExpectation hNM
  have hEΩ : ∀ x ∈ M, ⟪Ω, traceExpectation N τ x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ := fun x hx => by
    rw [hΩ _ (hE.map_mem' hx), hΩ x hx, hτ.traceExpectation_trace hNM hx]
  obtain ⟨n, b, hb⟩ :=
    exists_isQuasiBasis_of_jonesIndex_ne_top h.isIIOneFactor_snd.1 hNM hτ h.index_ne_top
  refine ⟨ι, Ψ, TracialVector.conjugation M Ω, hι0, hιtr, hinj, hΨι, hΨe,
    (TracialVector.conjugation M Ω).continuous,
    fun x hx => TracialVector.conjugation_apply hcyc' htr'.isBalanced hx, fun S => ?_⟩
  rw [← SetLike.mem_coe, hrange, SetLike.mem_coe,
    TracialVector.mem_adjoin_iff_forall_mul_rmul_comm hcyc' htr' hE hEΩ hb,
    TracialVector.forall_mul_rmul_comm_iff_exists_conjugation hcyc' htr' hNM]

open scoped InnerProductSpace in
/-- **The basic construction is a factor of type II₁ of the same index** (Banica,
Theorem 13.8 (3), (4): `C` is a factor of type II₁ and `[C : B] = [B : A]`). Let `T, e, tr` be a
Jones tower of `N ⊆ M`, with `M` in standard form: a vector `Ω` is cyclic for `M` and its vector
state is the trace `τ` of `M`; let `p` be the orthogonal projection onto the closure of `N Ω`.
Then `T 2` acts faithfully on `H` by a `*`-homomorphism `Ψ` with `Ψ (ι x) = x` for `x` in `M`
and `Ψ (e 1) = p`, and its image is a von Neumann algebra `P`: a factor of type II₁ that
contains `M`, with `[P : M] = [M : N]`. -/
theorem exists_starAlgHom_level_two_isIIOneFactor (h : IsJonesTower N M T e tr)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) (Ω : H) (hΩ : ∀ x ∈ M, ⟪Ω, x Ω⟫_ℂ = τ x)
    (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v}) (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (hpr : Set.range p = closure {v : H | ∃ a ∈ N, a Ω = v}) :
    ∃ (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1) (Ψ : T 2 →⋆ₐ[ℂ] (H →L[ℂ] H))
      (P : VonNeumannAlgebra H),
      (∀ x, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N) ∧ (∀ x, tr (ι x) = τ x) ∧
      Function.Injective Ψ ∧ (∀ x (hx : (ι x : B) ∈ T 2), Ψ ⟨ι x, hx⟩ = x) ∧
      (∀ he : e 1 ∈ T 2, Ψ ⟨e 1, he⟩ = p) ∧ (∀ S : H →L[ℂ] H, S ∈ Ψ.range ↔ S ∈ P) ∧
      M ≤ P ∧ P.IsIIOneFactor ∧
      VonNeumannAlgebra.jonesIndex M P = VonNeumannAlgebra.jonesIndex N M := by
  obtain ⟨ι, Ψ, hι0, hιtr, hinj, hΨι, hΨe, hrange⟩ :=
    exists_starAlgHom_level_two_of_cyclic h hτ Ω hΩ hcyc p hp hpr
  obtain rfl := TracialVector.eq_expProj_of_range_eq hp hpr
  obtain ⟨hP, hPII, hidx⟩ := TracialVector.isIIOneFactor_basicConstruction_of_jonesIndex_ne_top
    h.isIIOneFactor_fst.1 h.isIIOneFactor_snd hτ h.le hcyc hΩ h.index_ne_top
  refine ⟨ι, Ψ, TracialVector.basicConstruction N M Ω, hι0, hιtr, hinj, hΨι, hΨe, fun S => ?_,
    TracialVector.le_basicConstruction, hPII, hidx⟩
  rw [← SetLike.mem_coe, hrange, ← hP, SetLike.mem_coe]

/-- **Formula (4.1.5) of Jones in the tower.** Let `T, e, tr` be a Jones tower of `N ⊆ M`, with
`M` in standard form on `H`: the trace `τ` of `M` is the vector functional of a vector `Ω` with
`M Ω` dense. Let `b` be a Pimsner–Popa basis of `M` over `N` for `τ`. Then the commutant of `N`
has a trace, and for every trace `σ` of the commutant of `N` the map
`x ↦ tr (e 1) • ∑ i, b i * x * star (b i)` is the conditional expectation of the commutant of
`N` onto the commutant of `M` that preserves `σ`: the constant of the formula is the trace of
the Jones projection. -/
theorem isConditionalExpectation_commutant_of_isJonesTower (h : IsJonesTower N M T e tr)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) {Ω : H}
    (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v}) (hΩ : ∀ x ∈ M, τ x = inner ℂ Ω (x Ω))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M τ E b) :
    (∃ σ, N.commutant.IsTrace σ) ∧ ∀ σ, N.commutant.IsTrace σ →
      IsConditionalExpectation M.commutant N.commutant σ
        (fun x => tr (e 1) • ∑ i, b i * x * star (b i)) := by
  have hN := h.isIIOneFactor_fst.1
  have hM := h.isIIOneFactor_snd.1
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb.isQuasiBasis.exists_sum_eq_smul_one hM hb.isExpectation
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hidx := jonesIndex_eq_of_isQuasiBasis_of_isFactor hN hb.isExpectation hτ
    (fun _ hx => hb.isConditionalExpectation.map_eq hx) hb.isQuasiBasis hr'
  have hr0 : 0 < (r : ℝ) :=
    lt_of_lt_of_le one_pos (hb.isQuasiBasis.one_le hb.isExpectation hr')
  have hτe : tr (e 1) = (((r : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [tr_e_eq_inv_jonesIndex h 0, hidx, ENNReal.ofReal_coe_nnreal, ENNReal.coe_toReal]
  have hnorm : ‖Ω‖ = 1 := by
    have h1 : inner ℂ Ω Ω = (1 : ℂ) := by
      rw [← hτ.2.1, hΩ 1 (one_mem M), one_apply_eq_self]
    have h3 : ‖Ω‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1, RCLike.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ω) two_ne_zero).mp h3
  have htrΩ : TracialVector.IsTracial M Ω := fun x hx y hy => by
    rw [← hΩ _ (mul_mem hx hy), ← hΩ _ (mul_mem hy hx)]
    exact hτ.2.2.1 x hx y hy
  have hEΩ : ∀ x ∈ M, inner ℂ Ω (E x Ω) = inner ℂ Ω (x Ω) := fun x hx => by
    rw [← hΩ _ (hb.isExpectation.map_mem' hx), ← hΩ x hx]
    exact hb.isConditionalExpectation.map_eq hx
  rw [hτe]
  exact ⟨⟨_, TracialVector.isTrace_commutant_of_isQuasiBasis hnorm hcyc htrΩ hb.isExpectation
    hEΩ hb.isQuasiBasis hr' hr0⟩, fun σ hσ =>
      TracialVector.isConditionalExpectation_commutant hN hnorm hcyc htrΩ hb.isExpectation hEΩ
        hb.isQuasiBasis hr' hr0 hσ⟩

section LevelTwo

universe u

/-- **The Jones tower is the iterated basic construction.** Let `T, e, tr` be a Jones tower of
`N ⊆ M`. Then the levels `T 1 ⊆ T 2 ⊆ …` with the Jones projections `e 2, e 3, …` and the same
trace form a Jones tower again: that of an inclusion `Q ⊆ P` of factors of type II₁ on a
Hilbert space, a copy of `T 1 ⊆ T 2`, whose Jones index is the index of `N` in `M`. -/
theorem exists_isJonesTower_succ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (h : IsJonesTower N M T e tr) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q P : VonNeumannAlgebra K),
      jonesIndex Q P = jonesIndex N M ∧
        IsJonesTower Q P (fun k => T (k + 1)) (fun k => if k = 0 then 0 else e (k + 1)) tr :=
  h.exists_isJonesTower_succ

/-- **Every step of a Jones tower is again a subfactor, of the same index** (Banica,
*Principles of operator algebras*, Theorem 13.8 (3), (4)). Let `T, e, tr` be a Jones tower of
`N ⊆ M`. Then every inclusion `T (k + 1) ⊆ T (k + 2)` is a copy of an inclusion `Q ⊆ P` of
factors of type II₁ on a Hilbert space: a star-isomorphism `Φ` of `T (k + 2)` onto `P` carries
`T (k + 1)` onto `Q`, the Jones index of `Q` in `P` is the index of `N` in `M`, and the trace
of `P` corresponds to `tr`. -/
theorem exists_isIIOneFactor_level {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (h : IsJonesTower N M T e tr) (k : ℕ) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q P : VonNeumannAlgebra K) (Φ : T (k + 2) ≃⋆ₐ[ℂ] P.toStarSubalgebra),
      Q ≤ P ∧ Q.IsIIOneFactor ∧ P.IsIIOneFactor ∧
      (∀ x : T (k + 2), (Φ x : K →L[ℂ] K) ∈ Q ↔ (x : B) ∈ T (k + 1)) ∧
      jonesIndex Q P = jonesIndex N M ∧ ∀ σ, P.IsTrace σ → ∀ x : T (k + 2), σ (Φ x) = tr x :=
  h.exists_isIIOneFactor_level k

end LevelTwo

/-! ### Towers of von Neumann algebras on one Hilbert space -/

section VonNeumannTower

variable {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
  {F F' : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- In a Jones tower of von Neumann algebras `L 0 ⊆ L 1 ⊆ …` on one Hilbert space every level
`L (k + 1)` has a conditional expectation onto `L k` that preserves the trace of the tower, and
the Jones projection `e (k + 1)` implements it. -/
theorem exists_isConditionalExpectation_level
    (hL : IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr) (k : ℕ) :
    ∃ F : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsConditionalExpectation (L k) (L (k + 1)) (fun x => tr x) F ∧
        ∀ x ∈ L (k + 1), e (k + 1) * x * e (k + 1) = F x * e (k + 1) :=
  hL.isAlgebraic.exists_isConditionalExpectation k

/-- In a Jones tower of von Neumann algebras on one Hilbert space, two conditional expectations
of `L (k + 1)` onto `L k` that preserve the trace of the tower agree on `L (k + 1)`. -/
theorem eq_of_isConditionalExpectation_level
    (hL : IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr) (k : ℕ)
    (hF : IsConditionalExpectation (L k) (L (k + 1)) (fun x => tr x) F)
    (hF' : IsConditionalExpectation (L k) (L (k + 1)) (fun x => tr x) F')
    {x : H →L[ℂ] H} (hx : x ∈ L (k + 1)) : F x = F' x := by
  have hE := hF.isExpectation
  have hE' := hF'.isExpectation
  refine hL.isAlgebraic.eq_of_tr_mul_eq (k := k) (hE.map_mem hx) (hE'.map_mem hx) fun z hz => ?_
  have hxz : x * z ∈ L (k + 1) := mul_mem hx (hE.le hz)
  rw [← hE.map_mul_right hx hz, ← hE'.map_mul_right hx hz]
  exact (hF.map_eq hxz).trans (hF'.map_eq hxz).symm

/-- **The expectation of the third level onto `M`.** Let a Jones tower of `N ⊆ M` consist of von
Neumann algebras `L 0 ⊆ L 1 = M ⊆ L 2 ⊆ …` on the Hilbert space of `M`. Then `L 2` has a
conditional expectation `F` onto `M` that preserves the trace of the tower; it is unique on
`L 2`, it is implemented by the second Jones projection, and it sends the first Jones
projection to the scalar `[M : N]⁻¹`. -/
theorem exists_isConditionalExpectation_level_two
    (hL : IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr) (hL1 : L 1 = M) :
    ∃ F : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsConditionalExpectation M (L 2) (fun x => tr x) F ∧
        (∀ F', IsConditionalExpectation M (L 2) (fun x => tr x) F' → ∀ x ∈ L 2, F' x = F x) ∧
        (∀ x ∈ L 2, e 2 * x * e 2 = F x * e 2) ∧
        F (e 1) = (((jonesIndex N M).toReal⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  subst hL1
  have h := hL.isAlgebraic
  obtain ⟨F, hF, hFe⟩ := h.exists_isConditionalExpectation 1
  have he1 : e 1 ∈ L 2 := h.e_mem 0
  refine ⟨F, hF, fun F' hF' x hx => eq_of_isConditionalExpectation_level hL 1 hF' hF hx, hFe, ?_⟩
  rw [← tr_e_eq_inv_jonesIndex hL 0]
  refine h.map_e_eq_smul_one 0 (hF.isExpectation.map_mem he1) fun z hz => ?_
  have hez : e 1 * z ∈ L 2 := mul_mem he1 (hF.isExpectation.le hz)
  rw [← hF.isExpectation.map_mul_right he1 hz]
  exact hF.map_eq hez

/-- **The levels of a tower of von Neumann algebras are factors of type II₁.** Let von Neumann
algebras `L 0 ⊆ L 1 ⊆ ⋯` on one Hilbert space form a Jones tower whose trace restricts to a
trace of every level. Then every level is a factor of type II₁. -/
theorem isIIOneFactor_level_of_isTrace
    (hL : IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr)
    (htr : ∀ k, (L k).IsTrace (fun x => tr x)) (k : ℕ) : (L k).IsIIOneFactor := by
  refine ⟨fun z hz hzc => ?_, not_finiteDimensional_level hL k, _, htr k⟩
  obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_isJonesTower hL k hz fun w hw =>
    (VonNeumannAlgebra.mem_commutant_iff.1 hzc w hw).symm
  exact ⟨a, by rw [ha, Algebra.algebraMap_eq_smul_one]⟩

/-- **A tower of von Neumann algebras can be restarted at every level.** Let von Neumann
algebras `L 0 ⊆ L 1 ⊆ ⋯` on one Hilbert space form a Jones tower of `N ⊆ M` whose trace
restricts to a trace of every level. Then every step `L k ⊆ L (k + 1)` has the index of
`N ⊆ M`, and the levels `L k ⊆ L (k + 1) ⊆ ⋯` with the projections `e (k + 1), e (k + 2), …`
form the Jones tower of `L k ⊆ L (k + 1)`: the tower is the iterated basic construction. -/
theorem isJonesTower_restart (hL : IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr)
    (htr : ∀ k, (L k).IsTrace (fun x => tr x)) (k : ℕ) :
    jonesIndex (L k) (L (k + 1)) = jonesIndex N M ∧
      IsJonesTower (L k) (L (k + 1)) (fun j => (L (k + j)).toStarSubalgebra)
        (fun j => if j = 0 then 0 else e (k + j)) tr := by
  have hfac := isIIOneFactor_level_of_isTrace hL htr
  exact ⟨by rw [hL.isAlgebraic.jonesIndex_level_eq (fun j => (hfac j).1) htr k, hL.jonesIndex_eq],
    hL.isAlgebraic.isJonesTower_restart hfac htr k⟩

/-- **A Jones tower of von Neumann algebras on one Hilbert space.** For every `n ≥ 1` there are
a Hilbert space `H`, von Neumann algebras `L 0 ⊆ L 1 ⊆ ⋯` on `H`, operators `e k` on `H` and a
linear functional `tr` on the bounded operators of `H` such that `L`, `e` and `tr` form the
Jones tower of `L 0 ⊆ L 1`, the functional `tr` restricts to a trace of every level, every
level is a factor of type II₁, and every step `L k ⊆ L (k + 1)` has index `n²`. Here `L 0`
commutes with `n` isometries of `H` with orthogonal ranges adding up to `H`, and `L (k + 1)`
consists of the operators whose matrix entries with respect to these isometries lie in
`L k`. -/
theorem exists_isJonesTower_vonNeumannAlgebra (n : ℕ) [NeZero n] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (L : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsJonesTower (L 0) (L 1) (fun k => (L k).toStarSubalgebra) e tr ∧
        (∀ k, (L k).IsTrace (fun x => tr x)) ∧
        ∀ k, (L k).IsIIOneFactor ∧ jonesIndex (L k) (L (k + 1)) = (n : ℝ≥0∞) ^ 2 := by
  obtain ⟨H, i1, i2, i3, N₀, v, hN₀, hv, hc⟩ :=
    GroupVonNeumann.exists_isIIOneFactor_isIsometryFamily n
  obtain ⟨tr, h, htr, hidx⟩ := SelfSimilar.exists_isJonesTower_level hv hN₀ hc
  exact ⟨H, i1, i2, i3, SelfSimilar.level v N₀, SelfSimilar.jones v, tr, h, htr,
    fun k => ⟨SelfSimilar.isIIOneFactor_level hv hN₀ k, hidx k⟩⟩

/-- **The setting of the Temperley–Lieb–Jones relations exists at every index `n²`.** For every
`n ≥ 1` there are factors `N ⊆ M` of type II₁ on a Hilbert space `H` with `[M : N] = n²`, a
Jones tower `L 0 = N ⊆ L 1 = M ⊆ L 2 ⊆ ⋯` of von Neumann algebras on `H` whose trace restricts
to a trace of every level, the conditional expectation `EN` of `M` onto `N` that preserves the
trace, and a Pimsner–Popa basis of `M` over `N` for `EN`. -/
theorem exists_isJonesTower_isPimsnerPopaBasis (n : ℕ) [NeZero n] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (L : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H)
      (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (EN : (H →L[ℂ] H) → (H →L[ℂ] H)) (m : ℕ)
      (b : Fin m → H →L[ℂ] H),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M = (n : ℝ≥0∞) ^ 2 ∧
        IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr ∧ L 0 = N ∧ L 1 = M ∧
        (∀ k, (L k).IsTrace (fun x => tr x)) ∧
        IsConditionalExpectation N M (fun x => tr x) EN ∧
        IsPimsnerPopaBasis N M (fun x => tr x) EN b := by
  obtain ⟨H, i1, i2, i3, L, e, tr, h, htr, hL⟩ := exists_isJonesTower_vonNeumannAlgebra n
  have hNM := h.le
  have hτ := htr 1
  obtain ⟨m, b, hb⟩ :=
    exists_isQuasiBasis_of_jonesIndex_ne_top (hL 1).1.1 hNM hτ h.index_ne_top
  have hE : IsConditionalExpectation (L 0) (L 1) (fun x => tr x)
      (traceExpectation (L 0) (fun x => tr x)) :=
    (hτ.isExpectation_traceExpectation hNM).isConditionalExpectation hτ
      fun x hx => hτ.traceExpectation_trace hNM hx
  exact ⟨H, i1, i2, i3, L 0, L 1, L, e, tr, _, m, b, (hL 0).1, (hL 1).1, hNM, (hL 0).2, h, rfl,
    rfl, htr, hE, hb.isPimsnerPopaBasis (hL 0).1 (hL 1).1 h.index_ne_top hE⟩

/-- **The Jones tower exists on the Hilbert space of the factors.** Every inclusion `N ⊆ M` of
factors of type II₁ of finite index on a Hilbert space `H` has a Jones tower
`L 0 = N ⊆ L 1 = M ⊆ L 2 ⊆ ⋯` of von Neumann algebras on `H` itself: its levels are factors of
type II₁, and its functional restricts to a trace of every level. -/
theorem exists_isJonesTower_vonNeumannAlgebra_of_jonesIndex_ne_top {N M : VonNeumannAlgebra H}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : jonesIndex N M ≠ ⊤) :
    ∃ (L : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr ∧ L 0 = N ∧ L 1 = M ∧
        (∀ k, (L k).IsIIOneFactor) ∧ ∀ k, (L k).IsTrace (fun x => tr x) :=
  exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hN hM hNM h

end VonNeumannTower

end Subfactor

end JonesTowerSanity

end Subfactor

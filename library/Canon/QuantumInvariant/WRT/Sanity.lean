/-
Tests for the quantum invariant of 3-manifolds of a simple Lie algebra.
-/
import Canon.QuantumInvariant.WRT
import Canon.QuantumInvariant.LinkValue.Sanity
import Canon.QuantumInvariant.WeightForm.Sanity
import Canon.QuantumInvariant.ClosureSurgery.Sanity
import Canon.RootSystem.ReducedWord.Sanity
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.QuantumInvariant.FirstKirbyMove
import Canon.Lemmas.QuantumInvariant.LevelOne
import Canon.Lemmas.QuantumInvariant.LevelOneSimple
import Canon.Lemmas.QuantumInvariant.ColourLinear
import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.Lemmas.QuantumInvariant.KinkValue
import Canon.Lemmas.QuantumInvariant.LevelNegOne
import Canon.Kirby.HandleSlide.Sanity
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.QuantumInvariant.Sl3Module
import Canon.Lemmas.RootSystem.TypeD4
import Canon.Lemmas.QuantumInvariant.WRTIndexTable
import Canon.Lemmas.QuantumInvariant.WRTRootColours
import Canon.Lemmas.QuantumInvariant.TrivialColourStrong
import Canon.Lemmas.QuantumInvariant.KirbyColourUnknot
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.Level

/-!
# Tests for the strong Kirby colours and levels, `WRT.Lie.IsValue` and `WRT.Lie.IsValueAt`

* The trivial module is a strong Kirby colour at `ζ = 1` and gives every link the invariant `1`;
  the colour zero, a weight that is not dominant and, for `sl₂`, the coefficient `s = v ^ (1 / 2)`
  give no strong Kirby colour.  The exponent `2 D` is `6`, `4`, `8`, `2` for the types `A₂`,
  `B₂`, `D₄`, `G₂`.
* The strong form is a further condition: at every root of unity the trivial module gives every
  link the invariant `1`, which is not zero and does not change under isotopies and handle
  slides, and at some root of unity it is not a strong Kirby colour of `sl₂`: a module `V_2`
  slid over an unknot with framing `0` in the Hopf link changes by the square of its twist.

* The box of the Kirby colour of `sl₂`, where `D = 2`, is `0 ≤ μ < 4` at `ζ = 1` and
  `0 ≤ μ < 8` at a primitive eighth root of unity; where `ζ ^ (2 * D)` is not a root of unity
  the box is empty and the colour is zero.  In the module `V_1` of `sl₂` the Kirby colour at
  `ζ = 1` has the coefficient `v + v⁻¹` at the weight `1`.  The box is a set of representatives
  of the weights modulo `2 * r * D`; the quantum dimension is the invariant of the unknot; the
  invariant is linear in the colour of each component.  In a colour module the invariants
  coloured by `Ω` are Laurent polynomials, without a pole away from zero.  The surgery formula
  gives `1` on the empty link and on the unknots with framing `±1`, and the invariant of the
  unknot coloured by `Ω` on the unknot with framing `0`.
* A strong Kirby level is a root of unity and its Cartan datum is simple: `2` is not a level,
  and the affine datum `A₁⁽¹⁾`, the datum `A₁ × A₁` and the datum without simple roots have no
  level.  In every colour module the invariants of the unknots with framing `±1` do not vanish
  and the invariant of a framed link does not depend on the braid word that presents it.  The
  value of the surgery formula is unchanged by an isotopy of the framed link and by a handle
  slide: the linking matrix keeps its numbers of positive and of negative eigenvalues.  It is
  unchanged by a crossing on two new strands of the braid word, the first Kirby move: an
  unlinked unknot with framing `±1` multiplies the invariant by that of the unknot and adds
  one eigenvalue of its sign to the linking matrix.  The invariants coloured by `Ω`, and
  with them the value of the surgery formula, do not depend on the colour module nor on the
  reduced word of the longest element.
* The number `1` is a strong Kirby level of a Cartan datum exactly when the datum is that of a
  simple Lie algebra: of `sl₂`, `sl₃`, `so₅` and the Lie algebra of type `G₂`, for instance.
  For `sl₂` it is a level at which a link with `m` components has the invariant `30 ^ m`, a
  link with `Ω` on one component and modules `V_λ` on the others has the invariant
  `30 * ∏ (λ + 1)`, and the surgery formula gives `30 ^ (m - σ₊ - σ₋)`: the product `S¹ × S²`
  has the invariant `30`.  For every simple Lie algebra the invariants at the level `1` are the
  numbers `c ^ (m - σ₊ - σ₋)` for a positive integer `c`, the invariant of `S¹ × S²`.
* At a strong Kirby level the 3-sphere has the invariant `1`.  A manifold with an invariant is
  not empty, compact and connected; the relation is invariant under diffeomorphisms that keep
  the orientation; there is no invariant at a number that is not a root of unity.
* The invariant at `ξ` is read at the levels `ζ` with `ζ ^ (2 * D) = ξ`: for `sl₂`, where
  `D = 2`, at the fourth roots of `ξ`; `ξ` is a root of unity; the sphere has the value `1` at
  `ζ ^ (2 * D)` for every level `ζ`, and it has a value at `ξ` exactly when `ξ` is
  `ζ ^ (2 * D)` for a level `ζ`.  When the invariant at the levels over `ξ` does not depend on
  the level, the relation at `ξ` has that one value.
* Away from `ζ = 1`, for `sl₂`: in every colour module at `ζ ≠ 0` the unknot with the framing
  `f` coloured by `Ω(ζ)` has the invariant `∑ ζ ^ (f k (k + 2)) [k + 1] ^ 2`, the sum over the
  box.  At `ζ = i` this is `10 + 20 (-i) ^ f`: the unknots with the framings `1` and `-1` have
  the conjugate invariants `10 - 20 i` and `10 + 20 i`, and the surgery formula gives
  `-(1 + 2 i) / 5` on the unknot with the framing `2` and `-(1 - 2 i) / 5` on its mirror image.
  At a primitive sixth root of unity the invariants of the unknots with the framings `±1`
  vanish: it is not a strong Kirby level, no manifold has an invariant at this level, and the
  invariant at a primitive cube root of unity `ξ` is not read at its fourth root `-ξ`.
* For every Cartan datum the unknots with the framings `±1` coloured by `Ω` have the invariant
  `∑ μ, dim_q (V_μ) ^ 2 * v ^ (±(μ, μ + 2ρ))` over the box, evaluated at `ζ`.  For `sl₂` this
  sum vanishes at every root of unity whose order is `2` modulo `4` and not `2`: none of them
  is a strong Kirby level and none has an invariant; at `ζ = -1`, of order `2`, both unknots
  have the invariant `-10`.  At every strong Kirby level of `sl₂` a manifold obtained by surgery
  along the unknot with the framing `f` has the invariant `G f / (G 1 ^ σ₊ * G (-1) ^ σ₋)`,
  where `G f = ∑ ζ ^ (f k (k + 2)) [k + 1] ^ 2`.
* At `ζ = -1`, for `sl₂`, where `v = 1` and the box is `{0, 1, 2, 3}`: in every colour module
  the closure of a braid word coloured by `Ω(-1)` has the invariant `∏ (10 + 20 (-1) ^ f)` over
  the components, a factor `30` for an even framing `f` and `-10` for an odd one.  It is an
  invariant of framed links and the strong form of the handle slide holds, but sliding one
  circle of the Hopf link with the framings `1`, `0` over the other gives the framings `1`, `3`
  and changes the invariant from `-300` to `100`: `-1` is not a strong Kirby level, no manifold
  has an invariant at this level, and the invariant at `ξ = 1` is not read at its fourth root
  `-1`, while the 3-sphere has the invariant `1` at `ξ = 1`.
* Habiro and Lê's colour: the coefficient of `Ω(ζ)` at a dominant weight with coordinates less
  than `2 r D`, with `D` the index of the root lattice in the weight lattice, is the value of the
  quantum invariant of the unknot coloured by that module, `[μ + 1]` for `sl₂`, and the other
  coefficients vanish; `ζ` is a level exactly when this colour is a strong Kirby colour, and the
  invariant is then the surgery formula for this colour.  The colour is a combination over
  `ℂ[v, v⁻¹]` of finitely many modules, and the invariant coloured by it is the sum over the
  colourings of the components by these modules that linearity gives.
* Over a primitive cube root of unity `ξ` three of the four fourth roots are strong Kirby levels
  of `sl₂`, those of order `3` and `12`, and `-ξ`, of order `6`, is not; likewise the root
  `i exp (π i / 10)` of `exp (2 π i / 5)` is none.  At the levels over `ξ = exp (2 π i / 3)` the
  unknot with the framing `f` coloured by `Ω` has the invariant `4 + 4 ζ ^ (3 f)`, `S¹ × S²`
  has the invariant `8`, and the lens space `L(4, 1)` has `1 + i` at `exp (π i / 6)` and `1` at
  `exp (2 π i / 3)`: two values at one `ξ`.
-/

namespace WRT

namespace Lie

open scoped Manifold ContDiff

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum

section Box

/-- For `sl₂`, where `D = 2`, at `ζ = 1`, where `r = 1`, the box of the Kirby colour is
`0 ≤ μ < 4`. -/
theorem mem_kirbyColor_box_sl2_one_iff (μ : Fin 1 → ℤ) :
    μ ∈ IsStrongKirbyLevel.box (typeA 1) 1 ↔ 0 ≤ μ 0 ∧ μ 0 < 4 := by
  have h : orderOf ((1 : ℂ) ^ (2 * (typeA 1).index)) = 1 := by simp
  constructor
  · intro hμ
    have := hμ 0
    rw [h, index_typeA_one] at this
    exact this
  · intro hμ i
    rw [Subsingleton.elim i 0, h, index_typeA_one]
    exact hμ

/-- For `sl₂` at a root of unity `ζ` with `ζ ^ 4 = -1`, where `r = 2`, the box of the Kirby
colour is `0 ≤ μ < 8`. -/
theorem mem_kirbyColor_box_sl2_iff_of_pow_four (ζ : ℂ) (hζ : ζ ^ 4 = -1) (μ : Fin 1 → ℤ) :
    μ ∈ IsStrongKirbyLevel.box (typeA 1) ζ ↔ 0 ≤ μ 0 ∧ μ 0 < 8 := by
  have h : orderOf (ζ ^ (2 * (typeA 1).index)) = 2 := by
    rw [index_typeA_one, show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, hζ,
      orderOf_neg_one]
    simp
  constructor
  · intro hμ
    have := hμ 0
    rw [h, index_typeA_one] at this
    exact this
  · intro hμ i
    rw [Subsingleton.elim i 0, h, index_typeA_one]
    exact hμ

/-- When `ζ ^ (2 * D)` is not a root of unity the box of the Kirby colour is empty. -/
theorem kirbyColor_box_eq_empty {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (C : CartanDatum I) (ζ : ℂ) (h : ¬ IsOfFinOrder (ζ ^ (2 * C.index))) :
    IsStrongKirbyLevel.box C ζ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ => ?_
  have := hμ (Classical.arbitrary I)
  rw [orderOf_eq_zero h] at this
  norm_num at this
  omega

/-- When `2 * r * D` is positive, the box of the Kirby colour is a set of representatives of the
weights modulo `2 * r * D`: every weight is congruent, coordinate by coordinate, to exactly one
weight of the box. -/
theorem existsUnique_mem_box_dvd_sub {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (ζ : ℂ) (h : 0 < 2 * (orderOf (ζ ^ (2 * C.index)) : ℤ) * C.index) (μ : I → ℤ) :
    ∃! ν, ν ∈ IsStrongKirbyLevel.box C ζ ∧
      ∀ i, 2 * (orderOf (ζ ^ (2 * C.index)) : ℤ) * C.index ∣ μ i - ν i := by
  set n : ℤ := 2 * (orderOf (ζ ^ (2 * C.index)) : ℤ) * C.index with hn
  refine ⟨fun i => μ i % n, ⟨fun i => ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩,
    fun i => ⟨μ i / n, by have := Int.mul_ediv_add_emod (μ i) n; linarith⟩⟩, ?_⟩
  rintro ν ⟨hν, hd⟩
  funext i
  have h2 : μ i % n = ν i % n :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hd i))
  rw [h2, Int.emod_eq_of_lt (hν i).1 (hν i).2]

end Box

section Colour

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂ) {N : ℕ}
  (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ))
  (col : Fin N → I → ℤ) (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))

/-- When `ζ ^ (2 * D)` is not a root of unity the Kirby colour is zero. -/
theorem kirbyColor_eq_zero_of_not_isOfFinOrder [Nonempty I]
    (h : ¬ IsOfFinOrder (ζ ^ (2 * C.index))) (μ : I → ℤ) :
    IsStrongKirbyLevel.kirbyColor C ζ ρ col μ = 0 := by
  rw [IsStrongKirbyLevel.kirbyColor, kirbyColor_box_eq_empty C ζ h,
    if_neg (Set.notMem_empty μ)]

/-- A weight that is not the colour of a basis vector of the module has the coefficient zero in
the Kirby colour computed in that module: the module has to contain `V_μ` for the weights `μ` of
the box. -/
theorem kirbyColor_eq_zero_of_forall_ne (μ : I → ℤ) (h : ∀ a, col a ≠ μ) :
    IsStrongKirbyLevel.kirbyColor C ζ ρ col μ = 0 := by
  rw [IsStrongKirbyLevel.kirbyColor, IsStrongKirbyLevel.quantumDim]
  split_ifs
  · exact Finset.sum_eq_zero fun a _ => if_neg fun h' => h a h'.symm
  · rfl

/-- The quantum dimension is the invariant of the unknot with framing `0` coloured by `V_μ`: the
state sum of the empty word on one strand, for the colour with the coefficient `1` at `μ`. -/
theorem quantumDim_eq_braidValue_nil_one (μ : I → ℤ) :
    IsStrongKirbyLevel.quantumDim C ratParam ρ col μ =
      braidValue C ratParam ρ col c ([] : List (Fin (1 - 1) × Bool))
        fun _ ν => if μ = ν then 1 else 0 := by
  rw [braidValue_nil_one, IsStrongKirbyLevel.quantumDim]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- With the Kirby colour on the component named `j`, the invariant of a closed braid, before
the evaluation at `ζ`, is linear in the colour of each named component.  So a condition on the
invariants with single modules `V_λ` on the components other than `j`, as in the strong form of
the handle slide, is the same condition for all combinations of these modules. -/
theorem braidValue_update_colour_add_smul {n m : ℕ} (w : List (Fin (n - 1) × Bool))
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Function.Injective e) (j a₀ : Fin m)
    (κ : Fin m → (I → ℤ) → RatFunc ℂ) (t : RatFunc ℂ) (x y : (I → ℤ) → RatFunc ℂ) :
    braidValue C ratParam ρ col c w (fun k μ => ∑ a, if e a = k then
        Function.update (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col else κ a)
          a₀ (t • x + y) a μ else 0) =
      t * braidValue C ratParam ρ col c w (fun k μ => ∑ a, if e a = k then
          Function.update (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col else κ a)
            a₀ x a μ else 0) +
        braidValue C ratParam ρ col c w (fun k μ => ∑ a, if e a = k then
          Function.update (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col else κ a)
            a₀ y a μ else 0) :=
  braidValue_sum_update_add_smul C ratParam ρ col c w he _ a₀ t x y

/-- The empty link: the surgery formula gives `1`, the invariant of the 3-sphere. -/
theorem surgeryValue_nil_zero :
    IsValue.surgeryValue C ζ ρ col c ([] : List (Fin (0 - 1) × Bool)) = 1 := by
  rw [IsValue.surgeryValue, ReshetikhinTuraev.inertia_linkingMatrix_nil_zero.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_zero.2, IsStrongKirbyLevel.kirbyValue,
    IsStrongKirbyColor.value,
    braidValue_nil_zero]
  simp

/-- The unknot with framing `0`, whose linking matrix is zero: the surgery formula gives the
invariant of the unknot coloured by `Ω`, without normalisation. -/
theorem surgeryValue_nil_one :
    IsValue.surgeryValue C ζ ρ col c ([] : List (Fin (1 - 1) × Bool)) =
      IsStrongKirbyLevel.kirbyValue C ζ ρ col c ([] : List (Fin (1 - 1) × Bool)) := by
  rw [IsValue.surgeryValue, ReshetikhinTuraev.inertia_linkingMatrix_nil_one.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.2]
  simp

/-- The unknot `U₊` with framing `1`, on which surgery gives the 3-sphere: the surgery formula
gives `1` when the invariant of `U₊` coloured by `Ω` does not vanish at `ζ`. -/
theorem surgeryValue_pos_kink
    (h : IsStrongKirbyLevel.kirbyValue C ζ ρ col c
      ([(0, true)] : List (Fin (2 - 1) × Bool)) ≠ 0) :
    IsValue.surgeryValue C ζ ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 := by
  rw [IsValue.surgeryValue, ReshetikhinTuraev.inertia_linkingMatrix_pos_kink.1,
    ReshetikhinTuraev.inertia_linkingMatrix_pos_kink.2, pow_one, pow_zero, mul_one, div_self h]

/-- The unknot `U₋` with framing `-1`, on which surgery gives the 3-sphere: the surgery formula
gives `1` when the invariant of `U₋` coloured by `Ω` does not vanish at `ζ`. -/
theorem surgeryValue_neg_kink
    (h : IsStrongKirbyLevel.kirbyValue C ζ ρ col c
      ([(0, false)] : List (Fin (2 - 1) × Bool)) ≠ 0) :
    IsValue.surgeryValue C ζ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) = 1 := by
  rw [IsValue.surgeryValue, ReshetikhinTuraev.inertia_linkingMatrix_neg_kink.1,
    ReshetikhinTuraev.inertia_linkingMatrix_neg_kink.2, pow_one, pow_zero, one_mul, div_self h]

/-- Where the invariant of `U₊` coloured by `Ω` vanishes at `ζ`, the surgery formula on `U₊`
divides by zero and gives `0`: the formula is meant for the `ζ` at which these invariants do not
vanish. -/
theorem surgeryValue_pos_kink_of_eq_zero
    (h : IsStrongKirbyLevel.kirbyValue C ζ ρ col c
      ([(0, true)] : List (Fin (2 - 1) × Bool)) = 0) :
    IsValue.surgeryValue C ζ ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) = 0 := by
  rw [IsValue.surgeryValue, h, zero_div]

/-- In a colour module the invariant of a closed braid coloured by `Ω` is a Laurent polynomial
in the variable: its denominator does not vanish at any complex number other than zero, so the
evaluation at a root of unity meets no pole. -/
theorem IsColourModule.eval_denom_braidValue_ne_zero {w₀ : List I}
    (h : IsColourModule C ζ ρ col w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool)) {ζ' : ℂ}
    (hζ' : ζ' ≠ 0) :
    Polynomial.eval₂ (RingHom.id ℂ) ζ'
      (RatFunc.denom (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
        fun _ => IsStrongKirbyLevel.kirbyColor C ζ ρ col)) ≠ 0 := by
  refine eval₂_denom_ne_zero_of_mem_laurentRing
    (braidValue_mem_laurentRing h.1 h.2.1 w _ fun _ μ => ?_) hζ'
  unfold IsStrongKirbyLevel.kirbyColor
  split_ifs
  · exact sum_K_neg_twoRho_mem_laurentRing (IsLongestWord.isFiniteType C h.2.1) h.1 μ
  · exact Subring.zero_mem _

end Colour

section Sl2

variable
  (ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin 2) (Fin 2) (RatFunc ℂ))

/-- For `sl₂` at `ζ = 1`, computed in the module `V_1` of dimension `2` (given by the action of
the `K_μ`, with `v = X ^ 2`): the Kirby colour has the coefficient `v + v⁻¹`, the quantum
dimension of `V_1`, at the weight `1`, and `0` at every other weight. -/
theorem kirbyColor_sl2
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((ratParam ^ (2 * μ 0) : (RatFunc ℂ)ˣ) : RatFunc ℂ), 0;
          0, ((ratParam ^ (-(2 * μ 0)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)])
    (μ : Fin 1 → ℤ) :
    IsStrongKirbyLevel.kirbyColor (typeA 1) 1 ρ (fun _ _ => 1) μ =
      if μ = fun _ => 1 then RatFunc.X ^ 2 + (RatFunc.X ^ 2)⁻¹ else 0 := by
  by_cases hμ : μ = fun _ => 1
  · subst hμ
    have hb : (fun _ : Fin 1 => (1 : ℤ)) ∈ IsStrongKirbyLevel.box (typeA 1) 1 :=
      (mem_kirbyColor_box_sl2_one_iff _).mpr (by norm_num)
    rw [IsStrongKirbyLevel.kirbyColor, if_pos hb, IsStrongKirbyLevel.quantumDim, hK]
    simp [Fin.sum_univ_two, twoRho_typeA_one, ratParam, add_comm]
  · rw [if_neg hμ]
    exact kirbyColor_eq_zero_of_forall_ne _ _ _ _ _ fun a h => hμ h.symm

end Sl2

section Level

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}

/-- A strong Kirby level is a root of unity. -/
theorem isOfFinOrder_of_isStrongKirbyLevel (h : IsStrongKirbyLevel C ζ) : IsOfFinOrder ζ :=
  (isStrongKirbyLevel_iff.1 h).2.1

/-- A Cartan datum with a strong Kirby level is that of a simple Lie algebra. -/
theorem IsStrongKirbyLevel.isSimple (h : IsStrongKirbyLevel C ζ) : C.IsSimple :=
  (isStrongKirbyLevel_iff.1 h).1

/-- The number `2` is not a strong Kirby level, for any Cartan datum. -/
theorem not_isStrongKirbyLevel_two : ¬ IsStrongKirbyLevel C 2 := fun h => by
  have h2 := (isStrongKirbyLevel_iff.1 h).2.1
  rw [isOfFinOrder_iff_pow_eq_one] at h2
  obtain ⟨n, hn, h1⟩ := h2
  have : (2 : ℝ) ^ n = 1 := by
    have := congrArg (fun z : ℂ => ‖z‖) h1
    simpa using this
  exact absurd this (ne_of_gt (one_lt_pow₀ (by norm_num) hn.ne'))

/-- At a strong Kirby level the Weyl group has a longest element: the datum is of finite
type. -/
theorem IsStrongKirbyLevel.exists_isLongestWord (h : IsStrongKirbyLevel C ζ) :
    ∃ w₀ : List I, C.IsLongestWord w₀ := by
  obtain ⟨N, ρ, col, w₀, -, hw, -⟩ := (isStrongKirbyLevel_iff.1 h).2.2.1
  exact ⟨w₀, hw⟩

/-- The affine datum `A₁⁽¹⁾`, whose Weyl group is infinite, has no strong Kirby level. -/
theorem not_isStrongKirbyLevel_affineA1 (ζ : ℂ) : ¬ IsStrongKirbyLevel affineA1 ζ := fun h =>
  ReducedWordSanity.affineA1_no_longest h.exists_isLongestWord

/-- A datum on two nodes that are not joined in the Dynkin diagram, such as `A₁ × A₁`, the datum
of the Lie algebra `sl₂ × sl₂`, which is not simple, has no strong Kirby level. -/
theorem not_isStrongKirbyLevel_of_cartan_eq_zero (C : CartanDatum (Fin 2))
    (h : C.cartan 0 1 = 0) (ζ : ℂ) : ¬ IsStrongKirbyLevel C ζ := fun hζ =>
  WeightFormSanity.not_isSimple_of_cartan_eq_zero C h (isStrongKirbyLevel_iff.1 hζ).1

/-- The Cartan datum without simple roots, the datum of the zero Lie algebra, has no strong
Kirby level. -/
theorem not_isStrongKirbyLevel_of_isEmpty [IsEmpty I] : ¬ IsStrongKirbyLevel C ζ := fun h =>
  (isStrongKirbyLevel_iff.1 h).1.2.1.1.elim isEmptyElim

/-- At a strong Kirby level the invariants of the unknots with framing `1` and `-1`, coloured by
`Ω`, do not vanish, in any colour module. -/
theorem IsStrongKirbyLevel.kirbyValue_kink_ne_zero (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) :
    IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) ≠ 0 ∧
      IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) ≠ 0 :=
  have h' := (isStrongKirbyLevel_iff.1 h).2.2.2 N ρ col w₀ hρ
  ⟨h'.1, h'.2.1⟩

/-- At a strong Kirby level the invariant of a framed link coloured by `Ω` does not depend on
the braid word that presents it, nor on the naming of its components. -/
theorem IsStrongKirbyLevel.kirbyValue_eq_of_isFramedClosure (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) {n n' m : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L e') :
    IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w =
      IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w' :=
  (((isStrongKirbyLevel_iff.1 h).2.2.2 N ρ col w₀ hρ).2.2 n n' m m w w' L L e e' hw hw').1
    ⟨Equiv.refl _, fun _ => false, Knot.Link.IsotopicB.of_eq (by ext i t; rfl), fun j => rfl⟩

/-- At a strong Kirby level the surgery formula gives `1` on the unknots with framing `1` and
`-1`, on which surgery gives the 3-sphere. -/
theorem IsStrongKirbyLevel.surgeryValue_kink (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) :
    IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 ∧
      IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) = 1 :=
  ⟨surgeryValue_pos_kink _ _ _ _ _ (h.kirbyValue_kink_ne_zero hρ).1,
    surgeryValue_neg_kink _ _ _ _ _ (h.kirbyValue_kink_ne_zero hρ).2⟩

/-- The invariant of a closed braid coloured by `Ω` does not depend on the colour module in
which it is computed, nor on the reduced word of the longest element: two colour modules give
the same number on every braid word.  So the conditions of a strong Kirby colour on these
invariants hold in one colour module exactly when they hold in every colour module. -/
theorem kirbyValue_eq_of_isColourModule {N N' : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N') (Fin N') (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {col' : Fin N' → I → ℤ} {w₀ w₀' : List I}
    (hρ : IsColourModule C ζ ρ col w₀) (hρ' : IsColourModule C ζ ρ' col' w₀') {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w =
      IsStrongKirbyLevel.kirbyValue C ζ ρ' col' (braiding C ratParam ρ' ρ' w₀') w :=
  hρ.kirbyValue_eq hρ' w

/-- The invariant with `Ω` on the component named `j` and modules of the root lattice on the
others, as in the strong form of the handle slide, does not depend on the colour module either,
when both colour modules contain the modules of the components. -/
theorem colouredValue_eq_of_isColourModule {N N' : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N') (Fin N') (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {col' : Fin N' → I → ℤ} {w₀ w₀' : List I}
    (hρ : IsColourModule C ζ ρ col w₀) (hρ' : IsColourModule C ζ ρ' col' w₀') {n m : ℕ}
    (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w) (j : Fin m)
    (β : Fin m → I → ℤ) (hβ : ∀ a, a ≠ j → C.toWeight (β a) ∈ Set.range col)
    (hβ' : ∀ a, a ≠ j → C.toWeight (β a) ∈ Set.range col') :
    colouredValue C ζ ρ col w₀ w e
        (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col
          else Pi.single (C.toWeight (β a)) 1) =
      colouredValue C ζ ρ' col' w₀' w e
        (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ' col'
          else Pi.single (C.toWeight (β a)) 1) := by
  rw [hρ.kirbyColor_eq hρ']
  refine hρ.colouredValue_eq hρ' w e _ fun a μ hμ => ?_
  by_cases ha : a = j
  · rw [if_pos ha] at hμ
    have hbox : μ ∈ IsStrongKirbyLevel.box C ζ := by
      by_contra hb
      exact hμ (by rw [IsStrongKirbyLevel.kirbyColor, if_neg hb])
    exact ⟨hρ.2.2 hbox, hρ'.2.2 hbox⟩
  · rw [if_neg ha] at hμ
    have hμβ : μ = C.toWeight (β a) := by
      by_contra hne
      exact hμ (Pi.single_eq_of_ne hne _)
    rw [hμβ]
    exact ⟨hβ a ha, hβ' a ha⟩

/-- At a strong Kirby level the value of the surgery formula is an invariant of the framed link
along which the surgery is done: two braid words whose framed closures are isotopic, after a
renaming of the components and a reversal of some of them, give the same value.  The invariant
coloured by `Ω` is the same by the definition of a strong Kirby colour, and the linking
matrices are congruent by a signed permutation, so that they have the same numbers of positive
and of negative eigenvalues. -/
theorem IsStrongKirbyLevel.surgeryValue_eq_of_isotopic (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) {n n' m m' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e')
    (hiso : L.IsotopicB L') :
    IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w =
      IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w' := by
  unfold IsValue.surgeryValue
  rw [(((isStrongKirbyLevel_iff.1 h).2.2.2 N ρ col w₀ hρ).2.2 n n' m m' w w' L L' e e' hw hw').1
    hiso,
    hw.posInertia_eq_of_isotopic hw' hiso, hw.negInertia_eq_of_isotopic hw' hiso]

/-- At a strong Kirby level the value of the surgery formula is unchanged by a handle slide, the
second Kirby move: two braid words whose framed closures differ by sliding one component over
another give the same value.  The invariant coloured by `Ω` is the same by the definition of a
strong Kirby colour, and the linking matrix changes by a congruence that is invertible over the
integers, so that Sylvester's law of inertia keeps the numbers `σ₊` and `σ₋`. -/
theorem IsStrongKirbyLevel.surgeryValue_eq_of_isHandleSlide (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) {n n' m m' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e')
    (hs : Kirby.IsHandleSlide L L') :
    IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w =
      IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w' := by
  unfold IsValue.surgeryValue
  rw [(((isStrongKirbyLevel_iff.1 h).2.2.2 N ρ col w₀ hρ).2.2 n n' m m' w w' L L' e e' hw hw').2.1
    hs,
    hw.posInertia_eq_of_isHandleSlide hw' hs, hw.negInertia_eq_of_isHandleSlide hw' hs]

/-- At a strong Kirby level the value of the surgery formula is unchanged by the first Kirby
move on the braid word.  The word `(n, b) :: w` on `n + 2` strands consists of the letters of
`w` on the first `n` strands and of one crossing of the two new strands, positive if `b` is true
and negative otherwise: its closure is the closure of `w` and an unknot with framing `1` or
`-1` that is not linked with it.  The invariant coloured by `Ω` is multiplied by that of the
unknot, which does not vanish, and the linking matrix gains one positive or one negative
eigenvalue. -/
theorem IsStrongKirbyLevel.surgeryValue_addKink (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
        (ReshetikhinTuraev.addKink w b) =
      IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w :=
  WRT.Lie.surgeryValue_addKink C ζ ρ col _ w b (h.kirbyValue_kink_ne_zero hρ).1
    (h.kirbyValue_kink_ne_zero hρ).2

/-- For `sl₂` the number `1` is a strong Kirby level: the colour `Ω(1)` is the sum of the
modules `V_0, …, V_3`, each with its quantum dimension as coefficient, and at `ζ = 1` the
invariant of a link coloured by it depends only on the number of components. -/
theorem isStrongKirbyLevel_typeA_one_one : IsStrongKirbyLevel (typeA 1) 1 := by
  refine isStrongKirbyLevel_one isSimple_typeA_one ?_
  obtain ⟨N, ρ, col, hρ, hrange, -⟩ :=
    exists_isHighestWeightSum_sl2_range ratParam (not_isOfFinOrder_ratFuncX (F := ℂ)) 4
  exact ⟨N, ρ, col, [0], hρ, ReducedWordSanity.typeA1_isLongestWord, fun μ hμ => by
    rw [hrange]
    exact (mem_box_typeA_one_one_iff μ).1 hμ⟩

/-- The number `1` is a strong Kirby level of the Cartan datum of every simple Lie algebra, and
of no other Cartan datum: a sum of highest weight modules that contains `V_μ` for the weights
`μ` of the box `0 ≤ μ i < 2 D` exists in finite type, and at `X = 1` the link invariants are
products of dimensions over the components. -/
theorem isStrongKirbyLevel_one_iff : IsStrongKirbyLevel C 1 ↔ C.IsSimple :=
  ⟨fun h => (isStrongKirbyLevel_iff.1 h).1, isStrongKirbyLevel_one_of_isSimple C⟩

/-- The number `1` is a strong Kirby level of `sl₃`, of `so₅` and of the Lie algebra of type
`G₂`. -/
theorem isStrongKirbyLevel_one_typeA2_typeB2_typeG2 :
    IsStrongKirbyLevel (typeA 2) 1 ∧ IsStrongKirbyLevel typeB2 1 ∧ IsStrongKirbyLevel typeG2 1 :=
  ⟨isStrongKirbyLevel_one_iff.2 WeightFormSanity.isSimple_typeA2,
    isStrongKirbyLevel_one_iff.2 WeightFormSanity.isSimple_typeB2,
    isStrongKirbyLevel_one_iff.2 WeightFormSanity.isSimple_typeG2⟩

/-- For `sl₂` at the level `1` the invariant of the closure of a braid word with `m`
components, all coloured by `Ω`, is `30 ^ m` in every colour module: the number
`30 = 1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 4 ^ 2` is the sum of the squares of the dimensions of the modules
`V_0, …, V_3` of the box, one factor from the coefficient of `V_μ` in `Ω` and one from the
module. -/
theorem kirbyValue_sl2_one {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)} (h : IsColourModule (typeA 1) 1 ρ col w₀)
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) 1 ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      30 ^ Fintype.card (ReshetikhinTuraev.Component w) :=
  kirbyValue_typeA_one_one h w

/-- For `sl₂` at the level `1`, the invariant that enters the strong form of the handle slide:
when the component `j` of the closure of a braid word carries `Ω` and every other component `a`
carries the module of highest weight `2 β a`, a weight of the root lattice, the invariant is
`30 * ∏ a ≠ j, (2 β a + 1)`, the value of `Ω` on the unknot times the dimensions of the
modules. -/
theorem colouredValue_sl2_one {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)} (h : IsColourModule (typeA 1) 1 ρ col w₀)
    {n m : ℕ} (w : List (Fin (n - 1) × Bool)) {e : Fin m → ReshetikhinTuraev.Component w}
    (he : Function.Bijective e) (j : Fin m) (β : Fin m → Fin 1 → ℤ)
    (hβ : ∀ a, a ≠ j → (typeA 1).toWeight (β a) ∈ Set.range col) :
    colouredValue (typeA 1) 1 ρ col w₀ w e
        (fun a => if a = j then IsStrongKirbyLevel.kirbyColor (typeA 1) 1 ρ col
          else Pi.single ((typeA 1).toWeight (β a)) 1) =
      ∏ a, if a = j then (30 : ℂ) else 2 * (β a 0 : ℂ) + 1 :=
  colouredValue_typeA_one_one h w he j β hβ

end Level

section Value

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ ξ z : ℂ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- An invariant at the level `ζ` exists only when `ζ` is a strong Kirby level. -/
theorem IsValue.isStrongKirbyLevel (h : IsValue C ζ M o z) : IsStrongKirbyLevel C ζ :=
  h.1

/-- An invariant at the level `ζ` exists only when `ζ` is a root of unity. -/
theorem isOfFinOrder_of_isValue (h : IsValue C ζ M o z) : IsOfFinOrder ζ :=
  (isStrongKirbyLevel_iff.1 h.1).2.1

/-- There is no invariant at the level `2`. -/
theorem not_isValue_two : ¬ IsValue C 2 M o z := fun h =>
  not_isStrongKirbyLevel_two h.1

/-- The 3-sphere has the invariant `1` at every strong Kirby level: it is obtained by surgery
along the empty link. -/
theorem IsStrongKirbyLevel.isValue_sphere (h : IsStrongKirbyLevel C ζ) :
    IsValue C ζ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      1 := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := (isStrongKirbyLevel_iff.1 h).2.2.1
  exact ⟨h, N, ρ, col, w₀, 0, [], hρ, Braid.isClosureSurgery_nil_sphere,
    (surgeryValue_nil_zero C ζ ρ col _).symm⟩

/-- The 3-sphere, presented by surgery along the unknot with framing `1`, has the invariant `1`
again: the normalisation of the surgery formula. -/
theorem IsStrongKirbyLevel.isValue_sphere_of_pos_kink (h : IsStrongKirbyLevel C ζ) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I),
      IsColourModule C ζ ρ col w₀ ∧
        Braid.IsClosureSurgery ([(0, true)] : List (Fin (2 - 1) × Bool))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
        IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
          ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := (isStrongKirbyLevel_iff.1 h).2.2.1
  exact ⟨N, ρ, col, w₀, hρ, Braid.isClosureSurgery_pos_kink_sphere, (h.surgeryValue_kink hρ).1⟩

/-- A manifold with an invariant is obtained by surgery on a framed link in the 3-sphere: it is
not empty, compact and connected. -/
theorem IsValue.nonempty_compactSpace_connectedSpace (h : IsValue C ζ M o z) :
    Nonempty M ∧ CompactSpace M ∧ ConnectedSpace M := by
  obtain ⟨-, N, ρ, col, w₀, n, w, -, hs, -⟩ := h
  exact ⟨hs.nonempty, hs.compactSpace, hs.connectedSpace⟩

/-- The empty manifold has no invariant. -/
theorem not_isValue_of_isEmpty [IsEmpty M] : ¬ IsValue C ζ M o z := fun h =>
  h.nonempty_compactSpace_connectedSpace.1.elim isEmptyElim

/-- The invariant is an invariant of oriented manifolds: the relation passes to a manifold that
is diffeomorphic by a diffeomorphism that keeps the orientation. -/
theorem IsValue.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsValue C ζ M o z) (hd : o.Diffeomorphic o') :
    IsValue C ζ M' o' z := by
  obtain ⟨hζ, N, ρ, col, w₀, n, w, hρ, hs, hz⟩ := h
  exact ⟨hζ, N, ρ, col, w₀, n, w, hρ, hs.of_diffeomorphic hd, hz⟩

/-- The affine datum `A₁⁽¹⁾` has no invariant. -/
theorem not_isValue_affineA1 {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (ζ z : ℂ) : ¬ IsValue affineA1 ζ M o z := fun h =>
  not_isStrongKirbyLevel_affineA1 ζ h.1

/-- The invariant of a 3-manifold does not depend on the colour module: `z` is an invariant of
`(M, o)` at the level `ζ` exactly when `ζ` is a strong Kirby level and, for some presentation of
the manifold by surgery along the closure of a braid word, `z` is the value of the surgery
formula in every colour module, along every reduced word of the longest element. -/
theorem isValue_iff_forall_isColourModule :
    IsValue C ζ M o z ↔ IsStrongKirbyLevel C ζ ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
        ∀ (N : ℕ)
          (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
            Matrix (Fin N) (Fin N) (RatFunc ℂ))
          (col : Fin N → I → ℤ) (w₀ : List I), IsColourModule C ζ ρ col w₀ →
            z = IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w := by
  constructor
  · rintro ⟨hl, N, ρ, col, w₀, n, w, hρ, hs, rfl⟩
    exact ⟨hl, n, w, hs, fun N' ρ' col' w₀' hρ' => hρ.surgeryValue_eq hρ' w⟩
  · rintro ⟨hl, n, w, hs, hz⟩
    obtain ⟨N, ρ, col, w₀, hρ⟩ := (isStrongKirbyLevel_iff.1 hl).2.2.1
    exact ⟨hl, N, ρ, col, w₀, n, w, hρ, hs, hz N ρ col w₀ hρ⟩

/-- The invariant of `sl₂` at the level `1`: the numbers `30 ^ (m - σ₊ - σ₋)`, for the
presentations of the manifold by surgery along the closure of a braid word with `m` components
whose linking matrix has `σ₊` positive and `σ₋` negative eigenvalues. -/
theorem isValue_typeA_one_one_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} :
    IsValue (typeA 1) 1 M o z ↔
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
        z = 30 ^ (Fintype.card (ReshetikhinTuraev.Component w) -
          ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia -
          ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia) := by
  constructor
  · rintro ⟨-, N, ρ, col, w₀, n, w, hρ, hs, hz⟩
    exact ⟨n, w, hs, hz.trans (surgeryValue_typeA_one_one hρ w)⟩
  · rintro ⟨n, w, hs, hz⟩
    obtain ⟨N, ρ, col, w₀, hρ⟩ := (isStrongKirbyLevel_iff.1 isStrongKirbyLevel_typeA_one_one).2.2.1
    exact ⟨isStrongKirbyLevel_typeA_one_one, N, ρ, col, w₀, n, w, hρ, hs,
      hz.trans (surgeryValue_typeA_one_one hρ w).symm⟩

/-- The product `S¹ × S²`, with any orientation, has the invariant `30` for `sl₂` at the level
`1`: it is obtained by surgery along the unknot with the framing `0`, whose linking matrix is
zero. -/
theorem isValue_typeA_one_one_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsValue (typeA 1) 1 (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 30 := by
  rw [isValue_typeA_one_one_iff]
  refine ⟨1, [], Braid.isClosureSurgery_nil_one_circleSphere o, ?_⟩
  rw [ReshetikhinTuraev.card_component_nil_one,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.2]
  norm_num

/-- The invariant of every simple Lie algebra at the level `1`: there is a positive integer
`c`, the invariant of the unknot with framing `0` coloured by `Ω`, such that the invariants of
an oriented 3-manifold are the numbers `c ^ (m - σ₊ - σ₋)`, for its presentations by surgery
along the closure of a braid word with `m` components whose linking matrix has `σ₊` positive
and `σ₋` negative eigenvalues.  For `sl₂` the integer is `30`. -/
theorem exists_pos_forall_isValue_one_iff (hC : C.IsSimple) :
    ∃ c : ℕ, 0 < c ∧ ∀ (M : Type*) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (z : ℂ),
      IsValue C 1 M o z ↔
        ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
          z = (c : ℂ) ^ (Fintype.card (ReshetikhinTuraev.Component w) -
            ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia -
            ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia) :=
  exists_forall_isValue_one_iff C hC

/-- For every simple Lie algebra the product `S¹ × S²`, with any orientation, has a positive
integer as its invariant at the level `1`: it is obtained by surgery along the unknot with the
framing `0`, whose linking matrix is zero. -/
theorem exists_pos_isValue_one_circleSphere (hC : C.IsSimple)
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    ∃ c : ℕ, 0 < c ∧
      IsValue C 1 (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o (c : ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_forall_isValue_one_iff C hC
  refine ⟨c, hc, (h _ o c).2 ⟨1, [], Braid.isClosureSurgery_nil_one_circleSphere o, ?_⟩⟩
  rw [ReshetikhinTuraev.card_component_nil_one,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.2]
  norm_num

/-- The invariant at `ξ` is an invariant at a level `ζ` with `ζ ^ (2 * D) = ξ`. -/
theorem isValueAt_iff :
    IsValueAt C ξ M o z ↔ ∃ ζ : ℂ, ζ ^ (2 * C.index) = ξ ∧ IsValue C ζ M o z :=
  Iff.rfl

/-- For `sl₂`, where `D = 2`, the invariant at `ξ` is an invariant at a level `ζ` with
`ζ ^ 4 = ξ`. -/
theorem isValueAt_typeA_one_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (ξ z : ℂ) :
    IsValueAt (typeA 1) ξ M o z ↔ ∃ ζ : ℂ, ζ ^ 4 = ξ ∧ IsValue (typeA 1) ζ M o z := by
  rw [isValueAt_iff, index_typeA_one]
  exact Iff.rfl

/-- An invariant at `ξ` exists only when `ξ` is a root of unity. -/
theorem isOfFinOrder_of_isValueAt (h : IsValueAt C ξ M o z) : IsOfFinOrder ξ := by
  obtain ⟨ζ, rfl, hz⟩ := h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_isValue hz)
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  rw [IsValueAt.levelRoot, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1,
    one_zpow]

/-- There is no invariant at `ξ = 2`. -/
theorem not_isValueAt_two : ¬ IsValueAt C 2 M o z := fun h => by
  have h2 := isOfFinOrder_of_isValueAt h
  rw [isOfFinOrder_iff_pow_eq_one] at h2
  obtain ⟨n, hn, h1⟩ := h2
  have : (2 : ℝ) ^ n = 1 := by
    have := congrArg (fun z : ℂ => ‖z‖) h1
    simpa using this
  exact absurd this (ne_of_gt (one_lt_pow₀ (by norm_num) hn.ne'))

/-- The 3-sphere has the invariant `1` at `ζ ^ (2 * D)`, for every strong Kirby level `ζ`. -/
theorem IsStrongKirbyLevel.isValueAt_sphere (h : IsStrongKirbyLevel C ζ) :
    IsValueAt C (ζ ^ (2 * C.index)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
  ⟨ζ, rfl, h.isValue_sphere⟩

/-- The set `Z_𝔤 = {ζ ^ (2 * D) | ζ ∈ Z'_𝔤}` of the roots of unity at which the invariant is
defined: the 3-sphere has a value at `ξ` exactly when `ξ = ζ ^ (2 * D)` for a strong Kirby level
`ζ`. -/
theorem exists_isValueAt_sphere_iff :
    (∃ z, IsValueAt C ξ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) z) ↔
      ∃ ζ : ℂ, ζ ^ (2 * C.index) = ξ ∧ IsStrongKirbyLevel C ζ := by
  constructor
  · rintro ⟨z, ζ, hζ, hz⟩
    exact ⟨ζ, hζ, hz.1⟩
  · rintro ⟨ζ, rfl, hζ⟩
    exact ⟨1, hζ.isValueAt_sphere⟩

/-- The invariant `τ_M (ξ)` of the source.  When the invariant of `(M, o)` at the levels `ζ`
with `ζ ^ (2 * D) = ξ` is one number `τ`, whatever the level and the surgery presentation (as
Habiro and Lê prove for integral homology spheres), the relation at `ξ` has exactly the value
`τ`. -/
theorem isValueAt_iff_eq_of_forall_isValue {τ : ℂ}
    (hex : ∃ ζ : ℂ, ζ ^ (2 * C.index) = ξ ∧ IsValue C ζ M o τ)
    (hind : ∀ (ζ z' : ℂ), ζ ^ (2 * C.index) = ξ → IsValue C ζ M o z' → z' = τ) :
    IsValueAt C ξ M o z ↔ z = τ := by
  constructor
  · rintro ⟨ζ, hζ, hz⟩
    exact hind ζ z hζ hz
  · rintro rfl
    exact hex

/-- The product `S¹ × S²` has the invariant `30` for `sl₂` at the root of unity `ξ = 1`, read
at the level `ζ = 1`. -/
theorem isValueAt_typeA_one_one_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsValueAt (typeA 1) 1 (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 30 :=
  ⟨1, one_zpow _, isValue_typeA_one_one_circleSphere o⟩

/-- For every simple Lie algebra the product `S¹ × S²`, with any orientation, has a positive
integer as an invariant at `ξ = 1`: its invariant at the level `1`. -/
theorem exists_pos_isValueAt_one_circleSphere (hC : C.IsSimple)
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    ∃ c : ℕ, 0 < c ∧
      IsValueAt C 1 (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o (c : ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_pos_isValue_one_circleSphere hC o
  exact ⟨c, hc, 1, one_zpow _, h⟩

/-- An invariant at `ξ` is an invariant of oriented manifolds. -/
theorem IsValueAt.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsValueAt C ξ M o z) (hd : o.Diffeomorphic o') :
    IsValueAt C ξ M' o' z := by
  obtain ⟨ζ, hζ, hz⟩ := h
  exact ⟨ζ, hζ, hz.of_diffeomorphic hd⟩

end Value

section Roots

variable {ζ : ℂ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- Away from `ζ = 1`: the Kirby colour of `sl₂` on the unknot with the framing `f`.  In every
colour module at a complex number `ζ ≠ 0`, on every braid word whose closure is the unknot with
the framing `f`, the invariant coloured by `Ω(ζ)` is `∑ ζ ^ (f k (k + 2)) [k + 1] ^ 2`, the sum
over the weights `k = 0, …, 4 r - 1` of the box, `r` the order of `ζ ^ 4`: the twist
`v ^ (k (k + 2) / 2)` of `V_k` to the power `f` times the square of its quantum dimension
`[k + 1] = ∑ j, ζ ^ (2 (2 j - k))`, with `v = ζ ^ 2`. -/
theorem kirbyValue_unknot_sl2 (hζ : ζ ≠ 0) (h : IsColourModule (typeA 1) ζ ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      ∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
        ζ ^ (f * ((k : ℤ) * (k + 2))) *
          (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2 :=
  kirbyValue_unknot_typeA_one hζ h hw

/-- A value away from `ζ = 1` that sees the sign of a crossing.  For `sl₂` at `ζ = i`, where the
box is `{0, 1, 2, 3}`, the invariant of the unknot `U₊` with the framing `1` coloured by `Ω` is
`10 - 20 i` and that of its mirror image `U₋`, with the framing `-1`, is the complex conjugate
`10 + 20 i`, in every colour module: `1 + 4 (∓i) + 9 + 16 (∓i)`, from the twists `1, -i, 1, -i`
and the quantum dimensions `1, -2, 3, -4` of `V_0, …, V_3` at `v = -1`. -/
theorem kirbyValue_kink_sl2_I (h : IsColourModule (typeA 1) Complex.I ρ col w₀) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) = 10 - 20 * Complex.I ∧
      IsStrongKirbyLevel.kirbyValue (typeA 1) Complex.I ρ col
        (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) = 10 + 20 * Complex.I :=
  ⟨kirbyValue_pos_kink_typeA_one_I h, kirbyValue_neg_kink_typeA_one_I h⟩

/-- For `sl₂` at `ζ = i` the unknot with the framing `f` coloured by `Ω` has the invariant
`10 + 20 (-i) ^ f`, in every colour module and on every braid word that presents it: `30` for
the framing `0`, `-10` for the framings `2` and `-2`. -/
theorem kirbyValue_unknot_sl2_I (h : IsColourModule (typeA 1) Complex.I ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        w = 10 + 20 * (-Complex.I) ^ f :=
  kirbyValue_unknot_typeA_one_I h hw

/-- The surgery formula away from `ζ = 1` sees the sign of the framing.  For `sl₂` at `ζ = i`
it gives `-(1 + 2 i) / 5` on the unknot with the framing `2` and the complex conjugate
`-(1 - 2 i) / 5` on the unknot with the framing `-2`, in every colour module and on all braid
words that present these unknots: the invariant `-10` of both unknots coloured by `Ω`, divided
by the invariant `10 - 20 i` of `U₊` for the positive eigenvalue of the linking matrix `(2)`
and by the invariant `10 + 20 i` of `U₋` for the negative eigenvalue of `(-2)`. -/
theorem surgeryValue_unknot_two_sl2_I (h : IsColourModule (typeA 1) Complex.I ρ col w₀)
    {n n' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {e : Fin 1 → ReshetikhinTuraev.Component w} {e' : Fin 1 → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => 2⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    (hw' : Braid.IsFramedClosure w'
      (⟨Knot.unknot.toSphere, fun _ => -2⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e') :
    IsValue.surgeryValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
        -(1 + 2 * Complex.I) / 5 ∧
      IsValue.surgeryValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w' =
        -(1 - 2 * Complex.I) / 5 :=
  surgeryValue_unknot_two_typeA_one_I h hw hw'

/-- Non-degeneracy fails at a root of unity.  At a primitive sixth root of unity `ζ`, where
`ζ ^ 4` has the order `3` and the box of `sl₂` is `{0, …, 11}`, the invariants of the unknots
with the framings `1` and `-1` coloured by `Ω` vanish in every colour module: the sum
`∑ ζ ^ (± k (k + 2)) [k + 1] ^ 2` is a multiple of the quadratic Gauss sum `∑ ζ ^ (k ^ 2)`,
which is zero for a root of unity of order `6`. -/
theorem kirbyValue_kink_sl2_of_isPrimitiveRoot_six (hζ : IsPrimitiveRoot ζ 6)
    (h : IsColourModule (typeA 1) ζ ρ col w₀) (b : Bool) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) = 0 :=
  kirbyValue_kink_typeA_one_of_isPrimitiveRoot_six hζ h b

/-- A root of unity that is not a strong Kirby level: a primitive sixth root of unity is not a
strong Kirby level of `sl₂`, although it has a colour module, because the invariant of the
unknot with the framing `1` coloured by `Ω` vanishes there. -/
theorem not_isStrongKirbyLevel_sl2_of_isPrimitiveRoot_six (hζ : IsPrimitiveRoot ζ 6) :
    ¬ IsStrongKirbyLevel (typeA 1) ζ :=
  not_isStrongKirbyLevel_typeA_one_of_isPrimitiveRoot_six hζ

/-- For `sl₂` every complex number has a colour module, whatever the order of `ζ ^ 4`. -/
theorem exists_isColourModule_sl2 (ζ : ℂ) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
        →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → Fin 1 → ℤ), IsColourModule (typeA 1) ζ ρ col [0] :=
  exists_isColourModule_typeA_one ζ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {z : ℂ}

/-- No manifold has an invariant of `sl₂` at the level of a primitive sixth root of unity. -/
theorem not_isValue_sl2_of_isPrimitiveRoot_six (hζ : IsPrimitiveRoot ζ 6) :
    ¬ IsValue (typeA 1) ζ M o z := fun h =>
  not_isStrongKirbyLevel_sl2_of_isPrimitiveRoot_six hζ h.1

/-- The invariant at `ξ` is not read at every root `ζ` of `ξ`.  For `sl₂` and a primitive cube
root of unity `ξ`, the fourth roots of `ξ` are `ξ`, `-ξ`, `i ξ` and `-i ξ`; the root `-ξ` is a
primitive sixth root of unity, which is not a strong Kirby level, so the invariant at `ξ` is
an invariant at one of the other three levels. -/
theorem isValueAt_sl2_iff_of_isPrimitiveRoot_three {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) :
    IsValueAt (typeA 1) ξ M o z ↔
      ∃ ζ : ℂ, ζ ^ 4 = ξ ∧ ζ ≠ -ξ ∧ IsValue (typeA 1) ζ M o z := by
  have h3 : ξ ^ 3 = 1 := hξ.pow_eq_one
  have h6 : IsPrimitiveRoot (-ξ) 6 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by linear_combination (ξ ^ 3 + 1) * h3) ?_
    intro l hl0 hl6 h
    have h20 : (2 : ℂ) ≠ 0 := by norm_num
    interval_cases l
    · exact h20 (by linear_combination (-(ξ ^ 2 - ξ + 1)) * h - h3)
    · exact hξ.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)
        (show ξ ^ 2 = 1 by linear_combination h)
    · exact h20 (by linear_combination -h - h3)
    · exact hξ.pow_ne_one_of_pos_of_lt one_ne_zero (by norm_num)
        (show ξ ^ 1 = 1 by linear_combination h - ξ * h3)
    · exact h20 (by
        linear_combination (-(ξ ^ 10 - ξ ^ 5 + 1)) * h - (ξ ^ 12 + ξ ^ 9 + ξ ^ 6 + ξ ^ 3 + 1) * h3)
  rw [isValueAt_typeA_one_iff]
  constructor
  · rintro ⟨ζ, h4, hz⟩
    refine ⟨ζ, h4, ?_, hz⟩
    rintro rfl
    exact not_isValue_sl2_of_isPrimitiveRoot_six h6 hz
  · rintro ⟨ζ, h4, -, hz⟩
    exact ⟨ζ, h4, hz⟩

end Roots

section Kink

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}

/-- The unknots with the framings `1` and `-1` coloured by the Kirby colour, for every Cartan
datum: in a colour module the invariant of the closure of `σ₀` (for `b` true) or of `σ₀⁻¹` (for
`b` false) on two strands is the evaluation at `ζ` of

`∑ μ, dim_q (V_μ) ^ 2 * v ^ (±(μ, μ + 2ρ))`,

the sum over the weights `μ` of the box, given as a finite set `T`: a kink acts on `V_μ` by the
twist scalar `v ^ (μ, μ + 2ρ) = X ^ (D (μ, μ + 2ρ))`, a negative kink by its inverse. -/
theorem kirbyValue_kink_eq_eval_sum {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (h : IsColourModule C ζ ρ col w₀) (b : Bool)
    (T : Finset (I → ℤ)) (hT : ∀ μ, μ ∈ T ↔ μ ∈ IsStrongKirbyLevel.box C ζ) :
    IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) =
      RatFunc.eval (RingHom.id ℂ) ζ
        (∑ μ ∈ T, IsStrongKirbyLevel.quantumDim C ratParam ρ col μ ^ 2 *
          RatFunc.X ^ ((if b then 1 else -1) * IsKnotValue.scaledCasimir C μ)) :=
  kirbyValue_kink h b T hT

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- For `sl₂` at `ζ = -1`, where `v = 1` and the box is `{0, 1, 2, 3}`, the unknots with the
framings `1` and `-1` coloured by the Kirby colour have the invariant `1 - 4 + 9 - 16 = -10`, in
every colour module: the twist scalar of `V_k` is `(-1) ^ k`. -/
theorem kirbyValue_kink_sl2_neg_one (h : IsColourModule (typeA 1) (-1) ρ col w₀) (b : Bool) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) = -10 :=
  kirbyValue_kink_typeA_one_neg_one h b

/-- Non-degeneracy fails at infinitely many roots of unity.  For `sl₂` and a root of unity `ζ`
whose order is `2` modulo `4` and not `2` (the orders `6, 10, 14, …`), the invariants of the
unknots with the framings `1` and `-1` coloured by the Kirby colour vanish at `ζ`, in every
colour module: with `r` the odd order of `ζ ^ 4`, the shift of `k` by `r` keeps the quantum
integer `[k + 1]` and changes the sign of `ζ ^ (k (k + 2))`. -/
theorem kirbyValue_kink_sl2_eq_zero_of_orderOf (h : IsColourModule (typeA 1) ζ ρ col w₀)
    (hord : orderOf ζ % 4 = 2) (h2 : orderOf ζ ≠ 2) (b : Bool) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) = 0 :=
  kirbyValue_kink_typeA_one_eq_zero h hord h2 b

/-- A root of unity whose order is `2` modulo `4` and not `2` is not a strong Kirby level of
`sl₂`: the colour `Ω(ζ)` is degenerate there. -/
theorem not_isStrongKirbyLevel_sl2_of_orderOf (hord : orderOf ζ % 4 = 2) (h2 : orderOf ζ ≠ 2) :
    ¬ IsStrongKirbyLevel (typeA 1) ζ :=
  not_isStrongKirbyLevel_typeA_one_of_orderOf hord h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {z : ℂ}

/-- There is no invariant of `sl₂` at a root of unity whose order is `2` modulo `4` and not
`2`. -/
theorem not_isValue_sl2_of_orderOf (hord : orderOf ζ % 4 = 2) (h2 : orderOf ζ ≠ 2) :
    ¬ IsValue (typeA 1) ζ M o z := fun h =>
  not_isStrongKirbyLevel_sl2_of_orderOf hord h2 h.1

/-- The invariant of `sl₂` at any strong Kirby level on surgery along an unknot.  At a strong
Kirby level `ζ` of `sl₂`, a manifold obtained from the 3-sphere by surgery along the unknot with
the integer framing `f` (a lens space for `f ≠ 0`) has the invariant
`G f / (G 1 ^ σ₊ * G (-1) ^ σ₋)`, where `G f = ∑ k < 4 r, ζ ^ (f k (k + 2)) [k + 1] ^ 2` is the
invariant of the unknot with the framing `f` coloured by `Ω(ζ)`, with `r` the order of `ζ ^ 4`
and `[k + 1] = ∑ j ≤ k, ζ ^ (2 (2 j - k))`, and `σ₊ = 1` if `f > 0`, `σ₋ = 1` if `f < 0`, and
they are `0` otherwise.  The twists `ζ ^ (k (k + 2))` enter with the sign of the framing. -/
theorem IsStrongKirbyLevel.isValue_sl2_of_isSurgery_unknot (h : IsStrongKirbyLevel (typeA 1) ζ)
    (f : ℤ)
    (hM : Kirby.IsSurgery
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsValue (typeA 1) ζ M o
      ((∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
        ζ ^ (f * ((k : ℤ) * (k + 2))) *
          (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) /
      ((∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
          ζ ^ ((k : ℤ) * (k + 2)) *
            (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) ^
            (if 0 < f then 1 else 0) *
        (∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
          ζ ^ (-((k : ℤ) * (k + 2))) *
            (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) ^
            (if f < 0 then 1 else 0))) :=
  h.isValue_typeA_one_of_isSurgery_unknot f hM

end Kink

section NegOne

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- The Kirby colour of `sl₂` at the level `ζ = -1` on every closed braid.  At `ζ = -1`, where
`v = 1` and the box is `{0, 1, 2, 3}`, the invariant of the closure of a braid word with all
components coloured by `Ω(-1)` is, in every colour module, the product over the components of
`30 = 1 + 4 + 9 + 16` for a component with an even framing and of `-10 = 1 - 4 + 9 - 16` for a
component with an odd framing: the module `V_k` enters a component with the framing `f` with
the sign `(-1) ^ (k f)`. -/
theorem kirbyValue_sl2_neg_one (h : IsColourModule (typeA 1) (-1) ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      ∏ k : ReshetikhinTuraev.Component w,
        if Even (ReshetikhinTuraev.linkingMatrix w k k) then (30 : ℂ) else -10 :=
  kirbyValue_typeA_one_neg_one h w

/-- At `ζ = -1` the invariant of `sl₂` with the Kirby colour is an invariant of framed links
without orientation: two closed braids whose framed closures are isotopic have the same
invariant, in every colour module. -/
theorem kirbyValue_sl2_neg_one_eq_of_isotopic
    (h : IsColourModule (typeA 1) (-1) ρ col w₀) {n n' m m' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e')
    (hiso : L.IsotopicB L') :
    IsStrongKirbyLevel.kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      IsStrongKirbyLevel.kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w' :=
  kirbyValue_typeA_one_neg_one_eq_of_isotopic h hw hw' hiso

/-- The strong form of the handle slide holds at `ζ = -1` for `sl₂`: when the component `i` of a
framed link is slid over the component `j`, the component `j` carries `Ω(-1)` and the other
components modules with highest weights in the root lattice, the two invariants agree, on all
closed braids that present the two links and in every colour module. -/
theorem colouredValue_sl2_neg_one_eq_of_isHandleSlideAt
    (h : IsColourModule (typeA 1) (-1) ρ col w₀) {n n' m m' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e')
    {f : Fin m ≃ Fin m'} {i j : Fin m} (β : Fin m → Fin 1 → ℤ)
    (hs : Kirby.IsHandleSlideAt f i j L L') :
    colouredValue (typeA 1) (-1) ρ col w₀ w e
        (fun a => if a = j then IsStrongKirbyLevel.kirbyColor (typeA 1) (-1) ρ col
          else Pi.single ((typeA 1).toWeight (β a)) 1) =
      colouredValue (typeA 1) (-1) ρ col w₀ w' e'
        (fun b => if f.symm b = j then IsStrongKirbyLevel.kirbyColor (typeA 1) (-1) ρ col
          else Pi.single ((typeA 1).toWeight (β (f.symm b))) 1) :=
  colouredValue_typeA_one_neg_one_eq_of_isHandleSlideAt h hw hw' β hs

/-- The invariance under handle slides fails at a root of unity where all the other conditions
hold.  The number `-1` is not a strong Kirby level of `sl₂`, although the invariants of the
unknots with framing `±1` coloured by `Ω(-1)` are `-10`, the invariant is one of framed links
and the strong form with root colours holds: sliding one circle of the Hopf link with the
framings `1`, `0` over the other gives the framings `1`, `3`, and the invariant changes from
`-10 * 30` to `-10 * -10`. -/
theorem not_isStrongKirbyLevel_sl2_neg_one : ¬ IsStrongKirbyLevel (typeA 1) (-1) :=
  not_isStrongKirbyLevel_typeA_one_neg_one_of_isHandleSlide (Kirby.isHandleSlide_hopfSlide 0 1)
    (by norm_num [Fin.prod_univ_two])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {z : ℂ}

/-- No manifold has an invariant of `sl₂` at the level `-1`. -/
theorem not_isValue_sl2_neg_one : ¬ IsValue (typeA 1) (-1) M o z := fun h =>
  not_isStrongKirbyLevel_sl2_neg_one h.1

/-- The invariant at `ξ = 1` is not read at every root of `ξ`.  For `sl₂` the fourth roots of
`1` are `1`, `-1`, `i` and `-i`; the root `1` is a strong Kirby level and the root `-1` is not,
so the invariant at `ξ = 1` is an invariant at one of the levels `1`, `i`, `-i`. -/
theorem isValueAt_sl2_one_iff :
    IsValueAt (typeA 1) 1 M o z ↔
      ∃ ζ : ℂ, ζ ^ 4 = 1 ∧ ζ ≠ -1 ∧ IsValue (typeA 1) ζ M o z := by
  rw [isValueAt_typeA_one_iff]
  constructor
  · rintro ⟨ζ, h4, hz⟩
    refine ⟨ζ, h4, ?_, hz⟩
    rintro rfl
    exact not_isValue_sl2_neg_one hz
  · rintro ⟨ζ, h4, -, hz⟩
    exact ⟨ζ, h4, hz⟩

/-- The 3-sphere has the invariant `1` of `sl₂` at `ξ = 1`.  It is the invariant at the level
`1`: the invariant at `ξ` is asked of some fourth root of `ξ` and not of every one, and the
fourth root `-1` of `1` is not a strong Kirby level. -/
theorem isValueAt_sl2_one_sphere :
    IsValueAt (typeA 1) 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 := by
  have h := isStrongKirbyLevel_typeA_one_one.isValueAt_sphere
  rwa [one_zpow] at h

end NegOne

section HopfSlide

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}

/-- The strong form of the handle slide on the Hopf link.  At a strong Kirby level, in every
colour module: let the circle `t ↦ (e^{it}, 0)` of the complex Hopf link, with the framing `k`,
carry `Ω`, and the circle `t ↦ (0, e^{it})`, with the framing `a`, a module `V_λ` of the colour
module with `λ` in the root lattice.  Sliding the second circle over the first gives the link
`Kirby.hopfSlide k` with the framings `k` and `a + k + 2`, and the coloured invariants of the
two links agree at `ζ`, on all closed braids that present the two framed links. -/
theorem IsStrongKirbyLevel.colouredValue_hopfSlide (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) (a k : ℤ)
    {n n' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {e : Fin 2 → ReshetikhinTuraev.Component w} {e' : Fin 2 → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w ⟨Kirby.complexHopf, ![k, a]⟩ e)
    (hw' : Braid.IsFramedClosure w' ⟨Kirby.hopfSlide k, ![k, a + k + 2]⟩ e')
    (β : I → ℤ) (hβ : C.toWeight β ∈ Set.range col) :
    colouredValue C ζ ρ col w₀ w e
        (fun c => if c = 0 then IsStrongKirbyLevel.kirbyColor C ζ ρ col
          else Pi.single (C.toWeight β) 1) =
      colouredValue C ζ ρ col w₀ w' e'
        (fun c => if c = 0 then IsStrongKirbyLevel.kirbyColor C ζ ρ col
          else Pi.single (C.toWeight β) 1) := by
  have hcod : Kirby.Codirected ((Kirby.hopfSlide k).component 1)
      (Kirby.complexHopf.component 1) := fun s t hst =>
    Kirby.hopfSlide_codirected_left k s t hst
  exact (((isStrongKirbyLevel_iff.1 h).2.2.2 N ρ col w₀ hρ).2.2 n n' 2 2 w w' _ _ e e' hw
    hw').2.2 (Equiv.refl _) 1 0
    (fun _ => β) (Kirby.isHandleSlideAt_hopfSlide a k) hcod fun _ _ => hβ

/-- The strong form of the handle slide on the Hopf link is not empty: closed braids that present
the complex Hopf link with the framings `k`, `a` and the link `Kirby.hopfSlide k` with the
framings `k`, `a + k + 2` exist, and at a strong Kirby level the invariants of two such braids,
with `Ω` on the first circle and a module `V_λ`, `λ` in the root lattice, on the second, agree. -/
theorem IsStrongKirbyLevel.exists_colouredValue_hopfSlide (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) (a k : ℤ)
    (β : I → ℤ) (hβ : C.toWeight β ∈ Set.range col) :
    ∃ (n n' : ℕ) (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
      (e : Fin 2 → ReshetikhinTuraev.Component w) (e' : Fin 2 → ReshetikhinTuraev.Component w'),
      Braid.IsFramedClosure w ⟨Kirby.complexHopf, ![k, a]⟩ e ∧
        Braid.IsFramedClosure w' ⟨Kirby.hopfSlide k, ![k, a + k + 2]⟩ e' ∧
        colouredValue C ζ ρ col w₀ w e
            (fun c => if c = 0 then IsStrongKirbyLevel.kirbyColor C ζ ρ col
              else Pi.single (C.toWeight β) 1) =
          colouredValue C ζ ρ col w₀ w' e'
            (fun c => if c = 0 then IsStrongKirbyLevel.kirbyColor C ζ ρ col
              else Pi.single (C.toWeight β) 1) := by
  obtain ⟨n, w, e, hw⟩ := Knot.IntFramedLink.exists_isFramedClosure
    (⟨Kirby.complexHopf, ![k, a]⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
  obtain ⟨n', w', e', hw'⟩ := Knot.IntFramedLink.exists_isFramedClosure
    (⟨Kirby.hopfSlide k, ![k, a + k + 2]⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
  exact ⟨n, n', w, w', e, e', hw, hw', h.colouredValue_hopfSlide hρ a k hw hw' β hβ⟩

end HopfSlide

section Nondegenerate

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- At the level `1` the invariant of `sl₂` is `1` on every manifold that is presented by surgery
along the closure of a braid word whose linking matrix has a nonzero determinant, as an integral
homology sphere is: then no eigenvalue of the linking matrix is zero, `σ₊ + σ₋` is the number `m`
of components, and the value is `30 ^ 0`.  The value `30` of `S¹ × S²` comes from the zero
eigenvalue of its linking matrix. -/
theorem isValue_typeA_one_one_of_det_ne_zero {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hs : Braid.IsClosureSurgery w M o) (hdet : (ReshetikhinTuraev.linkingMatrix w).det ≠ 0) :
    IsValue (typeA 1) 1 M o 1 := by
  rw [isValue_typeA_one_one_iff]
  refine ⟨n, w, hs, ?_⟩
  have h := Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero
    (ReshetikhinTuraev.linkingMatrix_isSymm w) hdet
  rw [Nat.sub_sub, h, Nat.sub_self, pow_zero]

/-- At the root of unity `ξ = 1` the invariant of `sl₂` has the value `1` on every manifold that
is presented by surgery along the closure of a braid word whose linking matrix has a nonzero
determinant, as an integral homology sphere is: it is the value at the level `ζ = 1`. -/
theorem isValueAt_typeA_one_one_of_det_ne_zero {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hs : Braid.IsClosureSurgery w M o) (hdet : (ReshetikhinTuraev.linkingMatrix w).det ≠ 0) :
    IsValueAt (typeA 1) 1 M o 1 :=
  ⟨1, one_zpow _, isValue_typeA_one_one_of_det_ne_zero hs hdet⟩

end Nondegenerate

section StrongColour

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}

/-- A root of unity is a strong Kirby level exactly when `Ω(ζ)`, computed in any colour module, is
a strong Kirby colour; the choice of the module does not matter. -/
theorem IsStrongKirbyLevel.isStrongKirbyColor (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) :
    IsStrongKirbyColor C ζ (IsStrongKirbyLevel.kirbyColor C ζ ρ col) := by
  obtain ⟨N', ρ', col', w', hρ', hΩ⟩ := h
  rwa [hρ.kirbyColor_eq hρ']

/-- The coefficients of a colour are invariant under the change of sign of `s` when `D` is even:
for `sl₂` they are Laurent polynomials in `v = s ^ 2`, so `s` itself is not a coefficient. -/
theorem ratParam_notMem_coeffRing_typeA_one :
    ((ratParam : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∉ IsStrongKirbyColor.coeffRing (typeA 1) := by
  have hX : ((ratParam : (RatFunc ℂ)ˣ) : RatFunc ℂ) = RatFunc.X := rfl
  intro hmem
  have key : ∀ x ∈ IsStrongKirbyColor.coeffRing (typeA 1),
      Polynomial.eval₂ (RingHom.id ℂ) 1 (RatFunc.denom x) ≠ 0 ∧
        Polynomial.eval₂ (RingHom.id ℂ) (-1) (RatFunc.denom x) ≠ 0 ∧
        RatFunc.eval (RingHom.id ℂ) 1 x = RatFunc.eval (RingHom.id ℂ) (-1) x := by
    have hgen : ∀ k : ℤ, Even k →
        Polynomial.eval₂ (RingHom.id ℂ) 1 (RatFunc.denom ((RatFunc.X : RatFunc ℂ) ^ k)) ≠ 0 ∧
        Polynomial.eval₂ (RingHom.id ℂ) (-1) (RatFunc.denom ((RatFunc.X : RatFunc ℂ) ^ k)) ≠ 0 ∧
        RatFunc.eval (RingHom.id ℂ) 1 ((RatFunc.X : RatFunc ℂ) ^ k) =
          RatFunc.eval (RingHom.id ℂ) (-1) ((RatFunc.X : RatFunc ℂ) ^ k) := by
      intro k hk
      have h1 := eval₂_denom_ne_zero_of_mem_laurentRing (zpow_mem_laurentRing (F := ℂ) k)
        (one_ne_zero : (1 : ℂ) ≠ 0)
      have h2 := eval₂_denom_ne_zero_of_mem_laurentRing (zpow_mem_laurentRing (F := ℂ) k)
        (neg_ne_zero.2 one_ne_zero : (-1 : ℂ) ≠ 0)
      refine ⟨h1, h2, ?_⟩
      have e : ∀ z : ℂ, (hz : z ≠ 0) →
          RatFunc.eval (RingHom.id ℂ) z ((RatFunc.X : RatFunc ℂ) ^ k) = z ^ k := by
        intro z hz
        have hnat : ∀ m : ℕ, RatFunc.eval (RingHom.id ℂ) z ((RatFunc.X : RatFunc ℂ) ^ m) = z ^ m :=
          fun m => by rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.eval_algebraMap]; simp
        obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
        · simpa using hnat m
        · have hmul := RatFunc.eval_mul (RingHom.id ℂ) z
            (eval₂_denom_ne_zero_of_mem_laurentRing (zpow_mem_laurentRing (-(m : ℤ))) hz)
            (eval₂_denom_ne_zero_of_mem_laurentRing (zpow_mem_laurentRing (m : ℤ)) hz)
          rw [← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, RatFunc.eval_one] at hmul
          rw [zpow_neg z, zpow_natCast z]
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← hnat m, ← zpow_natCast (RatFunc.X : RatFunc ℂ) m]
          exact hmul.symm
      rw [e 1 one_ne_zero, e (-1) (neg_ne_zero.2 one_ne_zero), one_zpow, hk.neg_one_zpow]
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · simpa [index_typeA_one, hX] using hgen 2 even_two
      · simpa [index_typeA_one, hX] using hgen (-2) even_two.neg
    | algebraMap c =>
      simp [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, RatFunc.eval_algebraMap]
    | add x y _ _ hx hy =>
      refine ⟨fun h0 => ?_, fun h0 => ?_, ?_⟩
      · obtain ⟨q, hq⟩ := RatFunc.denom_add_dvd x y
        have := congrArg (Polynomial.eval₂ (RingHom.id ℂ) 1) hq
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, h0, zero_mul] at this
        exact mul_ne_zero hx.1 hy.1 this
      · obtain ⟨q, hq⟩ := RatFunc.denom_add_dvd x y
        have := congrArg (Polynomial.eval₂ (RingHom.id ℂ) (-1)) hq
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, h0, zero_mul] at this
        exact mul_ne_zero hx.2.1 hy.2.1 this
      · rw [RatFunc.eval_add _ _ hx.1 hy.1, RatFunc.eval_add _ _ hx.2.1 hy.2.1, hx.2.2, hy.2.2]
    | mul x y _ _ hx hy =>
      refine ⟨fun h0 => ?_, fun h0 => ?_, ?_⟩
      · obtain ⟨q, hq⟩ := RatFunc.denom_mul_dvd x y
        have := congrArg (Polynomial.eval₂ (RingHom.id ℂ) 1) hq
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, h0, zero_mul] at this
        exact mul_ne_zero hx.1 hy.1 this
      · obtain ⟨q, hq⟩ := RatFunc.denom_mul_dvd x y
        have := congrArg (Polynomial.eval₂ (RingHom.id ℂ) (-1)) hq
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, h0, zero_mul] at this
        exact mul_ne_zero hx.2.1 hy.2.1 this
      · rw [RatFunc.eval_mul _ _ hx.1 hy.1, RatFunc.eval_mul _ _ hx.2.1 hy.2.1, hx.2.2, hy.2.2]
  have h := (key _ hmem).2.2
  rw [hX, RatFunc.eval_X, RatFunc.eval_X] at h
  norm_num at h

/-- A colour whose coefficient is `s` in place of a Laurent polynomial in `v = s ^ 2` is not a
colour of `sl₂`: `s` times the trivial module is not a strong Kirby colour. -/
theorem not_isStrongKirbyColor_single_ratParam :
    ¬ IsStrongKirbyColor (typeA 1) 1
        (Pi.single 0 ((ratParam : (RatFunc ℂ)ˣ) : RatFunc ℂ)) := fun h =>
  ratParam_notMem_coeffRing_typeA_one (by simpa using h.2.2.1.2.2 0)

/-- The module `V_{-1}` does not exist: a combination with a weight that is not dominant is not
a colour. -/
theorem not_isStrongKirbyColor_single_neg_one :
    ¬ IsStrongKirbyColor (typeA 1) 1 (Pi.single (fun _ => -1) 1) := fun h => by
  have := h.2.2.1.2.1 (fun _ => -1) (by simp) 0
  norm_num at this

/-- A colour has finitely many summands: the sum of all irreducible modules is none. -/
theorem not_isStrongKirbyColor_sum :
    ¬ IsStrongKirbyColor (typeA 1) 1 (fun μ => if 0 ≤ μ 0 then 1 else 0) := fun h =>
  Set.infinite_of_injective_forall_mem (f := fun (k : ℕ) (_ : Fin 1) => (k : ℤ))
    (fun _ _ e => Int.ofNat_injective (congrFun e 0)) (fun k => by simp) h.2.2.1.1

/-- The colour zero is not a strong Kirby colour: it vanishes on the unknots. -/
theorem not_isStrongKirbyColor_zero : ¬ IsStrongKirbyColor C ζ 0 := fun h => by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isColourModule C h.1.1 1
  refine (h.2.2.2 N ρ col w₀ hρ.1 hρ.2.1 (by simp)).1 ?_
  unfold IsStrongKirbyColor.value
  rw [braidValue, Finset.sum_eq_zero fun f _ => ?_, RatFunc.eval_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)), zero_mul]
  exact if_pos fun i => i.elim0

/-- The sum of one copy of the trivial module is a sum of highest weight modules with the colour
`0`. -/
theorem isHighestWeightSum_trivialRep_one :
    IsLinkValue.IsHighestWeightSum C ratParam (trivialRep C ratParam 1)
      (fun _ => (0 : I → ℤ)) := by
  refine ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨fun _ => 1, ?_, fun b h => absurd rfl h,
    fun i => ?_, fun i => ?_⟩, ?_⟩⟩
  · exact fun h => one_ne_zero (congrFun h 0)
  · simp
  · simp
  · intro y hy _ t _
    have hy0 : y 0 ≠ 0 := fun h => hy (funext fun b => by rw [Subsingleton.elim b 0, h]; rfl)
    refine ⟨algebraMap (RatFunc ℂ) _ (t 0 / y 0), ?_⟩
    funext b
    rw [Subsingleton.elim b 0, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Matrix.mulVec_diagonal]
    simp [div_mul_cancel₀ _ hy0]

/-- In every sum of highest weight modules the trivial module is one-dimensional. -/
theorem card_block_zero (hC : C.IsFiniteType) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (h0 : (0 : I → ℤ) ∈ Set.range col) : Fintype.card {a // col a = 0} = 1 := by
  classical
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  have key := sum_K_neg_twoRho_eq (pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX)
    hρ isHighestWeightSum_trivialRep_one hw₀ h0 ⟨0, rfl⟩
  have h1 := eval_one_sum_K_neg_twoRho hC hρ 0
  erw [key] at h1
  simp [RatFunc.eval_one] at h1
  exact_mod_cast h1.symm

/-- At the level `1` the trivial colour gives every closed braid, with any framing, the invariant
`1`, and the colours of the other components their dimensions. -/
theorem value_trivial_one (hC : C.IsFiniteType) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (h0 : (0 : I → ℤ) ∈ Set.range col) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyColor.value C 1 ρ col (braiding C ratParam ρ ρ w₀) (Pi.single 0 1) w = 1 := by
  classical
  have h1 := eval_one_braidValue hρ hw₀ w (fun _ => Pi.single 0 1) fun _ μ => by
    rw [Pi.single_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  refine h1.trans (Finset.prod_eq_one fun k _ => ?_)
  calc ∑ b, RatFunc.eval (RingHom.id ℂ) 1 ((Pi.single 0 1 : (I → ℤ) → RatFunc ℂ) (col b))
      = ∑ b, if col b = 0 then (1 : ℂ) else 0 := Finset.sum_congr rfl fun b _ => by
        rw [Pi.single_apply]
        split_ifs
        · exact RatFunc.eval_one _ _
        · exact RatFunc.eval_zero _ _
    _ = 1 := by
      rw [Finset.sum_boole, ← Fintype.card_subtype, card_block_zero hC hρ h0, Nat.cast_one]

/-- Proposition 8.6 of Habiro and Lê: the trivial module is a strong Kirby colour at `ζ = 1`,
and by `value_trivial_one` its invariants of links, so also of 3-manifolds, are all `1`. -/
theorem isStrongKirbyColor_trivial_one (hC : C.IsSimple) :
    IsStrongKirbyColor C 1 (Pi.single 0 1) := by
  classical
  refine ⟨hC, IsOfFinOrder.one, ⟨?_, ?_, fun μ => ?_⟩, fun N ρ col w₀ hρ hw₀ hsub => ?_⟩
  · exact (Set.finite_singleton 0).subset Pi.support_single_subset
  · intro μ hμ i
    rw [Set.eq_of_mem_singleton (Pi.support_single_subset hμ)]
    exact le_rfl
  · rw [Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  have h0 : (0 : I → ℤ) ∈ Set.range col := hsub (by simp)
  simp only [value_trivial_one hC.1 hρ hw₀ h0]
  refine ⟨one_ne_zero, one_ne_zero, fun n n' m m' w w' L L' e e' hL hL' =>
    ⟨fun _ => trivial, fun _ => trivial, fun f i j β _ _ hβ => ?_⟩⟩
  have hmem : ∀ (a : Fin m) μ,
      (if a = j then (Pi.single 0 1 : (I → ℤ) → RatFunc ℂ)
        else Pi.single (C.toWeight (β a)) 1) μ ∈ laurentRing ℂ := by
    intro a μ
    split_ifs <;> rw [Pi.single_apply] <;> split_ifs
    all_goals first | exact Subring.one_mem _ | exact Subring.zero_mem _
  have hcol : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)) {k : ℕ}
      (g : Fin k → ReshetikhinTuraev.Component v), Function.Bijective g →
      ∀ κ : Fin k → (I → ℤ) → RatFunc ℂ, (∀ a μ, κ a μ ∈ laurentRing ℂ) →
        colouredValue C 1 ρ col w₀ v g κ =
          ∏ a, ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (κ a (col b)) := by
    intro n v k g hg κ hκ
    have h1 := eval_one_braidValue hρ hw₀ v (fun c μ => ∑ a, if g a = c then κ a μ else 0)
      fun c μ => Subring.sum_mem _ fun a _ => by
        split_ifs
        · exact hκ a μ
        · exact Subring.zero_mem _
    refine h1.trans ?_
    rw [← (Equiv.ofBijective g hg).prod_comp]
    refine Finset.prod_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
    rw [Equiv.ofBijective_apply, Finset.sum_eq_single a
      (fun a' _ ha' => if_neg fun h' => ha' (hg.1 h')) (fun ha => absurd (Finset.mem_univ a) ha),
      if_pos rfl]
  rw [hcol w e hL.bijective _ hmem, hcol w' e' hL'.bijective _ fun b μ => hmem (f.symm b) μ]
  exact (Fintype.prod_equiv f.symm _ _ fun b => rfl).symm

/-- At the level `-1` of `sl₂` the trivial colour gives every closed braid, with any framing, the
invariant `1`: the trivial module does not see the sign of a framing. -/
theorem value_trivial_neg_one {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}
    (hρ : IsLinkValue.IsHighestWeightSum (typeA 1) ratParam ρ col)
    (hw₀ : (typeA 1).IsLongestWord w₀) (h0 : (0 : Fin 1 → ℤ) ∈ Set.range col) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyColor.value (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
      (Pi.single 0 1) w = 1 := by
  classical
  have h1 := hρ.eval_neg_one_braidValue_sl2 hw₀ w (fun _ => Pi.single 0 1) fun _ μ => by
    rw [Pi.single_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  refine h1.trans (Finset.prod_eq_one fun k _ => ?_)
  calc _ = ∑ b, if col b = 0 then (1 : ℂ) else 0 := Finset.sum_congr rfl fun b _ => by
        by_cases hb : col b = 0
        · simp [hb, RatFunc.eval_one]
        · simp [hb, RatFunc.eval_zero]
    _ = 1 := by
        rw [Finset.sum_boole, ← Fintype.card_subtype,
          card_block_zero isSimple_typeA_one.1 hρ h0, Nat.cast_one]

/-- The trivial module is a strong Kirby colour of `sl₂` at `ζ = -1`, where a module of odd
highest weight sees the parity of the framings and one of highest weight in the root lattice
does not: the strong form asks nothing of the colours outside the root lattice. -/
theorem isStrongKirbyColor_trivial_neg_one :
    IsStrongKirbyColor (typeA 1) (-1) (Pi.single 0 1) := by
  classical
  refine ⟨isSimple_typeA_one, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by norm_num⟩,
    ⟨?_, ?_, fun μ => ?_⟩, fun N ρ col w₀ hρ hw₀ hsub => ?_⟩
  · exact (Set.finite_singleton 0).subset Pi.support_single_subset
  · intro μ hμ i
    rw [Set.eq_of_mem_singleton (Pi.support_single_subset hμ)]
    exact le_rfl
  · rw [Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  have h0 : (0 : Fin 1 → ℤ) ∈ Set.range col := hsub (by simp)
  simp only [value_trivial_neg_one hρ hw₀ h0]
  refine ⟨one_ne_zero, one_ne_zero, fun n n' m m' w w' L L' e e' hL hL' =>
    ⟨fun _ => trivial, fun _ => trivial, fun f i j β _ _ _ => ?_⟩⟩
  have heven : ∀ (a : Fin m) μ,
      (if a = j then (Pi.single 0 1 : (Fin 1 → ℤ) → RatFunc ℂ)
        else Pi.single ((typeA 1).toWeight (β a)) 1) μ ≠ 0 → ¬ Odd (μ 0) := by
    intro a μ hμ
    split_ifs at hμ <;> rw [Pi.single_apply] at hμ <;> split_ifs at hμ with h
    · simp [h]
    · exact absurd rfl hμ
    · simp [h, toWeight_typeA_one]
    · exact absurd rfl hμ
  have hmem : ∀ (a : Fin m) μ,
      (if a = j then (Pi.single 0 1 : (Fin 1 → ℤ) → RatFunc ℂ)
        else Pi.single ((typeA 1).toWeight (β a)) 1) μ ∈ laurentRing ℂ := by
    intro a μ
    split_ifs <;> rw [Pi.single_apply] <;> split_ifs
    all_goals first | exact Subring.one_mem _ | exact Subring.zero_mem _
  have hcol : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)) {k : ℕ}
      (g : Fin k → ReshetikhinTuraev.Component v), Function.Bijective g →
      ∀ κ : Fin k → (Fin 1 → ℤ) → RatFunc ℂ, (∀ a μ, κ a μ ∈ laurentRing ℂ) →
        (∀ a μ, κ a μ ≠ 0 → ¬ Odd (μ 0)) →
          colouredValue (typeA 1) (-1) ρ col w₀ v g κ =
            ∏ a, ∑ b, RatFunc.eval (RingHom.id ℂ) (-1) (κ a (col b)) := by
    intro n v k g hg κ hκ hev
    refine (hρ.eval_neg_one_braidValue_sl2_of_bijective hw₀ v hg κ hκ).trans
      (Finset.prod_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    by_cases hb : κ a (col b) = 0
    · erw [hb, RatFunc.eval_zero, zero_mul]
    · rw [if_neg (hev a _ hb), mul_one]
  rw [hcol w e hL.bijective _ hmem heven,
    hcol w' e' hL'.bijective _ (fun b μ => hmem (f.symm b) μ) fun b μ => heven (f.symm b) μ]
  exact (Fintype.prod_equiv f.symm _ _ fun b => rfl).symm

/-- The strong form of the handle slide is a condition that a non-degenerate handle-slide colour
need not satisfy.  At some root of unity `ζ` the trivial colour of `sl₂` has the value `1` on
every closed braid, in every module that contains it, and is not a strong Kirby colour: in the
Hopf link with the framings `0`, `0` the circle with `V_2` slides over the one with `V_0` to an
isotopic link with the framing `2`, and the invariant is multiplied by `ζ ^ 16`. -/
theorem exists_value_eq_one_and_not_isStrongKirbyColor_trivial :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      (∀ (N : ℕ)
        (ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ))
        (col : Fin N → Fin 1 → ℤ) (w₀ : List (Fin 1)),
        IsHighestWeightSum (typeA 1) ratParam ρ col → (typeA 1).IsLongestWord w₀ →
        (0 : Fin 1 → ℤ) ∈ Set.range col → ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          IsStrongKirbyColor.value (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
            (Pi.single 0 1) w = 1) ∧
      ¬ IsStrongKirbyColor (typeA 1) ζ (Pi.single 0 1) := by
  obtain ⟨ζ, hfin, hnot⟩ := exists_not_isStrongKirbyColor_single_zero
    (Kirby.isHandleSlideAt_hopfSlide 0 0)
    (fun s t hst => Kirby.hopfSlide_codirected_left 0 s t hst)
    Kirby.isotopic_hopfSlide_zero.symm (by simp)
  exact ⟨ζ, hfin, fun N ρ col w₀ hρ hw₀ h0 n w => value_single_zero ζ hρ hw₀ h0 w, hnot⟩

/-- A colour that is trivial is no strong Kirby colour at a number that is not a root of
unity, nor for a Cartan datum that is not simple. -/
theorem not_isStrongKirbyColor_two (Ω : (I → ℤ) → RatFunc ℂ) : ¬ IsStrongKirbyColor C 2 Ω :=
  fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h.2.1
    have h2 : (2 : ℕ) ^ n = 1 := by exact_mod_cast h1
    exact absurd h2 (Nat.one_lt_two_pow hn.ne').ne'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ξ z : ℂ}

/-- The exponent `2 D` of the table of Habiro and Lê: `D` is `3` for `sl₃`, `2` for `so₅`
(which is `sp₄`, of type `C₂`), `4` for `so₈` and `1` for the type `G₂`. -/
theorem isValueAt_exponent :
    (IsValueAt (typeA 2) ξ M o z ↔ ∃ ζ : ℂ, ζ ^ 6 = ξ ∧ IsValue (typeA 2) ζ M o z) ∧
    (IsValueAt typeB2 ξ M o z ↔ ∃ ζ : ℂ, ζ ^ 4 = ξ ∧ IsValue typeB2 ζ M o z) ∧
    (IsValueAt typeD4 ξ M o z ↔ ∃ ζ : ℂ, ζ ^ 8 = ξ ∧ IsValue typeD4 ζ M o z) ∧
    (IsValueAt typeG2 ξ M o z ↔ ∃ ζ : ℂ, ζ ^ 2 = ξ ∧ IsValue typeG2 ζ M o z) := by
  have hA : (typeA 2).index = 3 := index_typeA_two
  have hB : typeB2.index = 2 := WeightFormSanity.index_typeB2
  have hG : typeG2.index = 1 := by
    simp [index, Matrix.det_fin_two, typeG2, CartanMatrix.G₂]
  simp only [isValueAt_iff, hA, hB, hG, typeD4_index]
  norm_num [zpow_ofNat]

/-- For every datum of finite type the exponent of the levels read at `ξ` is twice the index of
the root lattice in the weight lattice: `D = |X / Y|`. -/
theorem isValueAt_iff_index_rootLattice (hC : C.IsFiniteType) :
    IsValueAt C ξ M o z ↔ ∃ ζ : ℂ,
      ζ ^ (2 * (AddSubgroup.closure (Set.range C.simpleRoot)).index) = ξ ∧
        IsValue C ζ M o z :=
  isValueAt_iff_latticeIndex hC

/-- The box of the Kirby colour at a level read at `ξ` is fixed by the order of `ξ` and by `D`. -/
theorem exists_box_eq_of_isValueAt (h : IsValueAt C ξ M o z) :
    ∃ ζ : ℂ, IsValue C ζ M o z ∧
      IsStrongKirbyLevel.box C ζ =
        {μ | ∀ i, 0 ≤ μ i ∧ μ i < 2 * (orderOf ξ : ℤ) * C.index} :=
  h.exists_box_eq

open Classical in
/-- The strong form holds for all root colours, the combinations of modules with highest
weights in the root lattice whose coefficients have no pole at `ζ`, and not only for the modules
themselves. -/
theorem colouredValue_eq_of_rootColours_test (h : IsStrongKirbyLevel C ζ) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) {n n' m m' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e')
    {f : Fin m ≃ Fin m'} {i j : Fin m} (hs : Kirby.IsHandleSlideAt f i j L L')
    (hcod : Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i))
    (κ : Fin m → (I → ℤ) → RatFunc ℂ)
    (hreg : ∀ a μ, a ≠ j → Polynomial.eval₂ (RingHom.id ℂ) ζ (κ a μ).denom ≠ 0)
    (hsupp : ∀ a μ, a ≠ j → κ a μ ≠ 0 → μ ∈ Set.range col ∧ ∃ β, C.toWeight β = μ) :
    colouredValue C ζ ρ col w₀ w e
        (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col else κ a) =
      colouredValue C ζ ρ col w₀ w' e'
        (fun b => if f.symm b = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col
          else κ (f.symm b)) :=
  h.colouredValue_eq_of_rootColours hρ hw hw' hs hcod κ hreg hsupp

/-- The level `ζ = i` of `sl₂` is read at `ξ = i ^ 4 = 1`, and that of `sl₃` at `ξ = i ^ 6 = -1`. -/
theorem levelRoot_I :
    IsValueAt.levelRoot (typeA 1) Complex.I = 1 ∧ IsValueAt.levelRoot (typeA 2) Complex.I = -1 := by
  rw [IsValueAt.levelRoot, IsValueAt.levelRoot, index_typeA_one, index_typeA_two]
  norm_num [zpow_ofNat, pow_succ, Complex.I_mul_I]

end StrongColour

section SourceColour

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ z : ℂ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The colour of Habiro and Lê is the one computed from a colour module, in every finite type:
for a dominant weight `μ` with all coordinates less than `2 r D`, where `D = |X / Y|` and `r` is
the order of `ζ ^ (2 D)`, the coefficient is the only value of the quantum invariant of the
unknot with framing zero coloured by `V_μ`; at every other weight it is zero. -/
theorem kirbyColor_eq_unknot {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (h : IsColourModule C ζ ρ col w₀) (μ : I → ℤ) :
    let D := (AddSubgroup.closure (Set.range C.simpleRoot)).index
    let P := C.IsDominant μ ∧ ∀ i, μ i < 2 * (orderOf (ζ ^ (2 * D)) : ℤ) * (D : ℤ)
    (P → ∀ x, IsLinkValue C ratParam
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => μ) x ↔ x = IsStrongKirbyLevel.kirbyColor C ζ ρ col μ) ∧
      (¬ P → IsStrongKirbyLevel.kirbyColor C ζ ρ col μ = 0) := by
  intro D P
  have hP : μ ∈ IsStrongKirbyLevel.box C ζ ↔ P :=
    mem_box_iff_latticeIndex (IsLongestWord.isFiniteType C h.2.1) μ
  refine ⟨fun hμ x => ⟨fun hx => IsLinkValue.unique hx (h.isLinkValue_kirbyColor (hP.2 hμ)),
    fun hx => hx ▸ h.isLinkValue_kirbyColor (hP.2 hμ)⟩, fun hμ => ?_⟩
  rw [IsStrongKirbyLevel.kirbyColor, if_neg (mt hP.1 hμ)]

/-- The set `Z'_𝔤` of Habiro and Lê, for every Cartan datum: `ζ` is a level exactly when the
colour `∑ J_U (V_μ) V_μ`, over the dominant weights with coordinates less than `2 r D`, is a
strong Kirby colour. -/
theorem isStrongKirbyLevel_iff_unknot :
    let D := (AddSubgroup.closure (Set.range C.simpleRoot)).index
    let P : Set (I → ℤ) :=
      {μ | C.IsDominant μ ∧ ∀ i, μ i < 2 * (orderOf (ζ ^ (2 * D)) : ℤ) * (D : ℤ)}
    IsStrongKirbyLevel C ζ ↔ ∃ Ω : (I → ℤ) → RatFunc ℂ, IsStrongKirbyColor C ζ Ω ∧
      ∀ μ, (μ ∈ P → IsLinkValue C ratParam
          (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (fun _ => μ) (Ω μ)) ∧ (μ ∉ P → Ω μ = 0) := by
  intro D P
  have hP : C.IsFiniteType → IsStrongKirbyLevel.box C ζ = P := fun hC =>
    Set.ext fun μ => mem_box_iff_latticeIndex hC μ
  constructor
  · intro h
    rw [← hP h.isSimple.1]
    exact isStrongKirbyLevel_iff_unknotValues.1 h
  · rintro ⟨Ω, hK, hΩ⟩
    rw [← hP hK.1.1] at hΩ
    exact isStrongKirbyLevel_iff_unknotValues.2 ⟨Ω, hK, hΩ⟩

/-- The invariant `τ_M (ξ; ζ)` is `τ_M` of the colour of Habiro and Lê: the surgery formula for
the colour `∑ J_U (V_μ) V_μ` over their weights, at the `ζ` at which it is a strong Kirby
colour. -/
theorem isValue_iff_unknot :
    let D := (AddSubgroup.closure (Set.range C.simpleRoot)).index
    let P : Set (I → ℤ) :=
      {μ | C.IsDominant μ ∧ ∀ i, μ i < 2 * (orderOf (ζ ^ (2 * D)) : ℤ) * (D : ℤ)}
    IsValue C ζ M o z ↔ ∃ Ω : (I → ℤ) → RatFunc ℂ,
      (∀ μ, (μ ∈ P → IsLinkValue C ratParam
          (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (fun _ => μ) (Ω μ)) ∧ (μ ∉ P → Ω μ = 0)) ∧
      IsStrongKirbyColor C ζ Ω ∧
      ∃ (N : ℕ)
        (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
          Matrix (Fin N) (Fin N) (RatFunc ℂ))
        (col : Fin N → I → ℤ) (w₀ : List I) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsHighestWeightSum C ratParam ρ col ∧ C.IsLongestWord w₀ ∧
          Function.support Ω ⊆ Set.range col ∧ Braid.IsClosureSurgery w M o ∧
          z = IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w /
            (IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
                  ([(0, true)] : List (Fin (2 - 1) × Bool)) ^
                ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia *
              IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
                  ([(0, false)] : List (Fin (2 - 1) × Bool)) ^
                ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia) := by
  intro D P
  have hP : C.IsFiniteType → IsStrongKirbyLevel.box C ζ = P := fun hC =>
    Set.ext fun μ => mem_box_iff_latticeIndex hC μ
  constructor
  · intro h
    rw [← hP h.1.isSimple.1]
    exact isValue_iff_unknotValues.1 h
  · rintro ⟨Ω, hΩ, hK, hrest⟩
    rw [← hP hK.1.1] at hΩ
    exact isValue_iff_unknotValues.2 ⟨Ω, hΩ, hK, hrest⟩

/-- For `sl₂` the set `Z'_𝔤` without reference to modules: the colour has the quantum integer
`[μ + 1]` in `v = s ^ 2` at the weights `0 ≤ μ < 4 r`, where `r` is the order of `ζ ^ 4`, and
zero elsewhere. -/
theorem isStrongKirbyLevel_sl2_iff_quantumInteger :
    IsStrongKirbyLevel (typeA 1) ζ ↔ IsStrongKirbyColor (typeA 1) ζ fun μ =>
      if 0 ≤ μ 0 ∧ μ 0 < 4 * (orderOf (ζ ^ 4) : ℤ) then
        ∑ k ∈ Finset.range ((μ 0).toNat + 1),
          ((ratParam ^ (2 * (2 * (k : ℤ) - μ 0)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)
      else 0 :=
  isStrongKirbyLevel_typeA_one_iff

/-- `Ω^𝔤(ζ)` is a colour in the sense of Habiro and Lê, a combination with coefficients in
`B = ℂ[v, v⁻¹]` of the modules `V_μ` of the finitely many dominant weights of `P_ζ`, and every
one of these modules occurs. -/
theorem kirbyColor_isColour {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (h : IsColourModule C ζ ρ col w₀) :
    let D := (AddSubgroup.closure (Set.range C.simpleRoot)).index
    Function.support (IsStrongKirbyLevel.kirbyColor C ζ ρ col) =
        {μ | C.IsDominant μ ∧ ∀ i, μ i < 2 * (orderOf (ζ ^ (2 * D)) : ℤ) * (D : ℤ)} ∧
      (Function.support (IsStrongKirbyLevel.kirbyColor C ζ ρ col)).Finite ∧
      ∀ μ, IsStrongKirbyLevel.kirbyColor C ζ ρ col μ ∈ IsStrongKirbyColor.coeffRing C := by
  refine ⟨?_, h.isColour_kirbyColor.1, h.isColour_kirbyColor.2.2⟩
  rw [h.support_kirbyColor]
  exact Set.ext fun μ => mem_box_iff_latticeIndex (IsLongestWord.isFiniteType C h.2.1) μ

/-- The invariant coloured by `Ω^𝔤(ζ)` is the one this combination induces by linearity: the
sum, over the choices of a weight of `P_ζ` for each component, of the product of the quantum
dimensions times the invariant of the closure coloured by these modules, evaluated at `ζ`. -/
theorem kirbyValue_eq_sum_colourings {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (h : IsColourModule C ζ ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w =
      RatFunc.eval (RingHom.id ℂ) ζ
        (∑ φ ∈ Fintype.piFinset fun _ : ReshetikhinTuraev.Component w =>
            h.isColour_kirbyColor.1.toFinset,
          (∏ k, IsStrongKirbyLevel.kirbyColor C ζ ρ col (φ k)) *
            braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
              fun k => Pi.single (φ k) 1) := by
  classical
  let Ω := IsStrongKirbyLevel.kirbyColor C ζ ρ col
  let J : MultilinearMap (RatFunc ℂ)
      (fun _ : ReshetikhinTuraev.Component w => (I → ℤ) → RatFunc ℂ) (RatFunc ℂ) :=
    { toFun := braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
      map_update_add' := fun g k x y => by
        convert braidValue_update_add C ratParam ρ col _ w g k x y
      map_update_smul' := fun g k a x => by
        rw [smul_eq_mul]
        convert braidValue_update_smul C ratParam ρ col _ w g k a x }
  have hΩ : Ω = ∑ μ ∈ h.isColour_kirbyColor.1.toFinset, Ω μ • Pi.single μ 1 := by
    funext ν
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Set.Finite.mem_toFinset, Function.mem_support, ne_eq, ite_not]
    split_ifs with hν <;> simp [Ω, hν]
  show RatFunc.eval _ ζ (J fun _ => Ω) = _
  conv_lhs => rw [hΩ, MultilinearMap.map_sum_finset]
  congr 1
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

end SourceColour

section Twelfth

variable {ζ : ℂ}

private theorem zpow_eq_of_dvd (h12 : ζ ^ 12 = 1) {a b : ℤ} (h : 12 ∣ a - b) : ζ ^ a = ζ ^ b := by
  obtain ⟨t, ht⟩ := h
  have h0 : ζ ≠ 0 := fun hz => by simp [hz] at h12
  rw [show a = b + 12 * t by omega, zpow_add₀ h0, zpow_mul,
    show ζ ^ (12 : ℤ) = 1 by exact_mod_cast h12, one_zpow, mul_one]

/-- `[k + 1] ^ 2` is `0` or `1` when `v ^ 2 = ζ ^ 4` has order three. -/
private theorem sq_quantumInteger (h12 : ζ ^ 12 = 1) (h4 : ζ ^ 4 ≠ 1) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2 =
      if k % 3 = 2 then 0 else 1 := by
  rw [sq]
  exact FurtherTheory.Sl2LevelThree.qdim_mul_self
    (t := Units.mk0 ζ fun h0 => by simp [h0] at h12) h12 h4 k

/-- The sum over the box of the twists to the power `f` times the squares of the quantum
dimensions, when `ζ ^ 4` has order three. -/
private theorem sum_of_pow_twelve (h12 : ζ ^ 12 = 1) (h4 : ζ ^ 4 ≠ 1) (f : ℤ) :
    ∑ k ∈ Finset.range 12, ζ ^ (f * ((k : ℤ) * (k + 2))) *
        (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2 =
      4 + 4 * ζ ^ (3 * f) := by
  have h₀ : ∀ c : ℤ, 12 ∣ c → ζ ^ (f * c) = 1 := fun c hc => by
    rw [zpow_eq_of_dvd h12 (b := 0) (by simpa using dvd_mul_of_dvd_right hc f), zpow_zero]
  have h₃ : ∀ c : ℤ, 12 ∣ c - 3 → ζ ^ (f * c) = ζ ^ (3 * f) := fun c hc =>
    zpow_eq_of_dvd h12 (by rw [mul_comm 3 f, ← mul_sub]; exact dvd_mul_of_dvd_right hc f)
  rw [Finset.sum_congr rfl fun k _ => by rw [sq_quantumInteger h12 h4 k]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [h₃ 3 ⟨0, rfl⟩, h₃ 15 ⟨1, rfl⟩, h₀ 24 ⟨2, rfl⟩, h₀ 48 ⟨4, rfl⟩, h₃ 63 ⟨5, rfl⟩,
    h₃ 99 ⟨8, rfl⟩, h₀ 120 ⟨10, rfl⟩]
  ring

private theorem orderOf_pow_four (h12 : ζ ^ 12 = 1) (h4 : ζ ^ 4 ≠ 1) : orderOf (ζ ^ 4) = 3 :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  orderOf_eq_prime (by rw [← pow_mul]; exact h12) h4

/-- `exp (π i / 6)` is a twelfth root of unity with the cube `i` and the fourth power
`exp (2 π i / 3)`. -/
private theorem exp_pi_div_six :
    let ζ := Complex.exp (Real.pi * Complex.I / 6)
    ζ ^ 12 = 1 ∧ ζ ^ 4 ≠ 1 ∧ ζ ^ 3 = Complex.I ∧
      ζ ^ 4 = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  intro ζ
  have h3 : ζ ^ 3 = Complex.I := by
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : ζ ^ 4 = Complex.exp (2 * Real.pi * Complex.I / 3) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  exact ⟨by rw [show 12 = 3 * 4 from rfl, pow_mul, h3, Complex.I_pow_four],
    h4 ▸ (Complex.isPrimitiveRoot_exp 3 (by norm_num)).ne_one (by norm_num), h3, h4⟩

private theorem exp_two_pi_div_three :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
  exact_mod_cast Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- The set `Z'` of `sl₂` over a primitive cube root of unity `ξ`: of the four fourth roots of
`ξ`, the two of order twelve and the one of order three are strong Kirby levels, and the
primitive sixth root of unity `-ξ` is not.  So the roots `ζ` of one `ξ` differ in being
levels, as in §8.4.5 of Habiro and Lê. -/
theorem isStrongKirbyLevel_sl2_iff_of_pow_four_eq {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (hζ : ζ ^ 4 = ξ) : IsStrongKirbyLevel (typeA 1) ζ ↔ ζ ≠ -ξ := by
  have h3 : ξ ^ 3 = 1 := hξ.pow_eq_one
  constructor
  · rintro h rfl
    have hord : orderOf (-ξ) = 6 := by
      rw [neg_eq_neg_one_mul, Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all _ _)]
      · rw [← hξ.eq_orderOf, orderOf_neg_one]; simp
      · rw [← hξ.eq_orderOf, orderOf_neg_one]; norm_num
    exact not_isStrongKirbyLevel_sl2_of_orderOf (by rw [hord]) (by rw [hord]; norm_num) h
  · intro hne
    refine FurtherTheory.Sl2LevelThree.isStrongKirbyLevel_sl2_of_pow_twelve
      (by rw [show 12 = 4 * 3 from rfl, pow_mul, hζ, h3])
      (by rw [hζ]; exact hξ.ne_one (by norm_num)) fun h => hne ?_
    linear_combination ζ * h - hζ

/-- The root `ζ = exp (π i / 6)` of `ξ = exp (2 π i / 3)` is a strong Kirby level of `sl₂`:
`exp (2 π i / (8 k + 4))` at `k = 1`. -/
theorem isStrongKirbyLevel_sl2_twelfth :
    IsStrongKirbyLevel (typeA 1) (Complex.exp (Real.pi * Complex.I / 6)) :=
  FurtherTheory.Sl2LevelThree.isStrongKirbyLevel_sl2_exp_pi_div_six

/-- The root `exp (2 π i / 3) = i exp (π i / 6)` of the same `ξ`, of odd order, is a strong Kirby
level of `sl₂` as well. -/
theorem isStrongKirbyLevel_sl2_cubeRoot :
    IsStrongKirbyLevel (typeA 1) (Complex.exp (2 * Real.pi * Complex.I / 3)) :=
  FurtherTheory.Sl2LevelThree.isStrongKirbyLevel_sl2_exp_two_pi_div_three

/-- Two roots `ζ = exp (π i / 10)` and `i ζ` of one `ξ`, that is `exp (2 π i / (8 k + 4))` at
`k = 2`: the second has order ten and is not a strong Kirby level of `sl₂`. -/
theorem not_isStrongKirbyLevel_sl2_twentieth :
    (Complex.I * Complex.exp (Real.pi * Complex.I / 10)) ^ 4 =
        Complex.exp (Real.pi * Complex.I / 10) ^ 4 ∧
      ¬ IsStrongKirbyLevel (typeA 1) (Complex.I * Complex.exp (Real.pi * Complex.I / 10)) := by
  refine ⟨by rw [mul_pow, Complex.I_pow_four, one_mul], ?_⟩
  have e : Complex.I * Complex.exp (Real.pi * Complex.I / 10) =
      Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) / (10 : ℕ))) := by
    nth_rw 1 [← Complex.exp_pi_div_two_mul_I]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hord : orderOf (Complex.I * Complex.exp (Real.pi * Complex.I / 10)) = 10 := by
    rw [e]
    exact (Complex.isPrimitiveRoot_exp_of_coprime 3 10 (by norm_num) (by norm_num)).eq_orderOf.symm
  exact not_isStrongKirbyLevel_sl2_of_orderOf (by rw [hord]) (by rw [hord]; norm_num)

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

open Matrix in
/-- Where `ζ ^ 4` is a primitive cube root of unity every closed braid coloured by `Ω(ζ)` has the
invariant `4 ^ m ∑ (ζ ^ 3) ^ (x B x)`: the Gauss sum of the linking matrix `B` over the vectors `x`
modulo two, with `m` the number of components. -/
theorem kirbyValue_sl2_of_pow_twelve (h12 : ζ ^ 12 = 1) (h4 : ζ ^ 4 ≠ 1)
    (h : IsColourModule (typeA 1) ζ ρ col w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      4 ^ Fintype.card (ReshetikhinTuraev.Component w) *
        ∑ x : ReshetikhinTuraev.Component w → ZMod 2,
          (ζ ^ 3) ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
            (ReshetikhinTuraev.linkingMatrix w).mulVec fun c => ((x c).val : ℤ)) :=
  FurtherTheory.Sl2LevelThree.kirbyValue_eq
    (t := Units.mk0 ζ fun h0 => by simp [h0] at h12) h12 h4 h w

/-- Away from `ξ = 1`: where `ξ = ζ ^ 4` is a primitive cube root of unity, the box of `sl₂` is
`{0, …, 11}`, the squares of the quantum dimensions are `1, 1, 0, 1, 1, 0, …`, and the unknot
with the framing `f` coloured by `Ω` has the invariant `4 + 4 ζ ^ (3 f)` in every colour
module. -/
theorem kirbyValue_unknot_sl2_of_pow_twelve (h12 : ζ ^ 12 = 1) (h4 : ζ ^ 4 ≠ 1)
    (h : IsColourModule (typeA 1) ζ ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      4 + 4 * ζ ^ (3 * f) := by
  rw [kirbyValue_unknot_sl2 (fun h0 => by simp [h0] at h12) h hw, orderOf_pow_four h12 h4,
    show 4 * 3 = 12 from rfl, sum_of_pow_twelve h12 h4 f]

/-- At `ζ = exp (π i / 6)` the unknot with the framing `f` coloured by `Ω` has the invariant
`4 + 4 i ^ f` in every colour module. -/
theorem kirbyValue_unknot_sl2_twelfth
    (h : IsColourModule (typeA 1) (Complex.exp (Real.pi * Complex.I / 6)) ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) (Complex.exp (Real.pi * Complex.I / 6)) ρ col
        (braiding (typeA 1) ratParam ρ ρ w₀) w = 4 + 4 * Complex.I ^ f := by
  obtain ⟨h12, h4, h3, -⟩ := exp_pi_div_six
  rw [kirbyValue_unknot_sl2_of_pow_twelve h12 h4 h hw, zpow_mul,
    show Complex.exp (Real.pi * Complex.I / 6) ^ (3 : ℤ) = Complex.I by exact_mod_cast h3]

/-- At a level `ζ` of `sl₂` over a primitive cube root of unity a manifold obtained by surgery on
the unknot with the framing `f` has the invariant `G f / (G 1 ^ σ₊ * G (-1) ^ σ₋)` with
`G f = 4 + 4 ζ ^ (3 f)`. -/
theorem isValue_sl2_of_pow_twelve_of_isSurgery_unknot {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (h12 : ζ ^ 12 = 1) (h4 : ζ ^ 4 ≠ 1) (h3 : ζ ^ 3 ≠ -1)
    (f : ℤ)
    (hM : Kirby.IsSurgery
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsValue (typeA 1) ζ M o
      ((4 + 4 * ζ ^ (3 * f)) / ((4 + 4 * ζ ^ 3) ^ (if 0 < f then 1 else 0) *
        (4 + 4 * (ζ ^ 3)⁻¹) ^ (if f < 0 then 1 else 0))) := by
  have h := (FurtherTheory.Sl2LevelThree.isStrongKirbyLevel_sl2_of_pow_twelve
    h12 h4 h3).isValue_sl2_of_isSurgery_unknot f hM
  rw [orderOf_pow_four h12 h4, show 4 * 3 = 12 from rfl, sum_of_pow_twelve h12 h4 f] at h
  have h1 := sum_of_pow_twelve h12 h4 1
  have h2 := sum_of_pow_twelve h12 h4 (-1)
  simp only [one_mul, neg_one_mul] at h1 h2
  rw [h1, h2, show (3 : ℤ) * -1 = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
    show (3 : ℤ) * 1 = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast] at h
  exact h

/-- At the level `ζ = exp (π i / 6)` a manifold obtained by surgery on the unknot with the
framing `f` has the invariant `G f / (G 1 ^ σ₊ * G (-1) ^ σ₋)` with
`G f = 4 + 4 i ^ f`. -/
theorem isValue_sl2_twelfth_of_isSurgery_unknot {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (f : ℤ)
    (hM : Kirby.IsSurgery
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsValue (typeA 1) (Complex.exp (Real.pi * Complex.I / 6)) M o
      ((4 + 4 * Complex.I ^ f) / ((4 + 4 * Complex.I) ^ (if 0 < f then 1 else 0) *
        (4 - 4 * Complex.I) ^ (if f < 0 then 1 else 0))) := by
  obtain ⟨h12, h4, h3, -⟩ := exp_pi_div_six
  have h := isValue_sl2_of_pow_twelve_of_isSurgery_unknot h12 h4
    (by rw [h3]; intro e; simpa using congrArg Complex.re e) f hM
  rwa [zpow_mul, show Complex.exp (Real.pi * Complex.I / 6) ^ (3 : ℤ) = Complex.I by
    exact_mod_cast h3, h3, Complex.inv_I, mul_neg, ← sub_eq_add_neg] at h

/-- The lens space `L(4, 1)`, oriented as a quotient of the 3-sphere, has the invariant `1 + i`
of `sl₂` at the level `exp (π i / 6)`. -/
theorem isValue_sl2_twelfth_lens :
    letI := Quaternion.fact_finrank_euclideanSpace_four
    letI := Quaternion.fact_finrank_eq_three_add_one
    IsValue (typeA 1) (Complex.exp (Real.pi * Complex.I / 6))
      (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
      (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) (1 + Complex.I) := by
  have h := Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere] at h
  have hv := isValue_sl2_twelfth_of_isSurgery_unknot (-4) h
  have e : (4 + 4 * Complex.I ^ (-4 : ℤ)) / ((4 + 4 * Complex.I) ^ (if (0 : ℤ) < -4 then 1 else 0) *
      (4 - 4 * Complex.I) ^ (if (-4 : ℤ) < 0 then 1 else 0)) = 1 + Complex.I := by
    rw [if_neg (by norm_num), if_pos (by norm_num), zpow_neg,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four]
    have hne : (4 : ℂ) - 4 * Complex.I ≠ 0 := fun h0 => by
      simpa using congrArg Complex.re h0
    rw [pow_zero, pow_one, one_mul, div_eq_iff hne]
    linear_combination (4 : ℂ) * Complex.I_sq
  rwa [e] at hv

/-- The lens space `L(4, 1)` has the invariant `1` of `sl₂` at the level `exp (2 π i / 3)`. -/
theorem isValue_sl2_cubeRoot_lens :
    letI := Quaternion.fact_finrank_euclideanSpace_four
    letI := Quaternion.fact_finrank_eq_three_add_one
    IsValue (typeA 1) (Complex.exp (2 * Real.pi * Complex.I / 3))
      (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
      (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) 1 := by
  have h := Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere] at h
  set q := Complex.exp (2 * Real.pi * Complex.I / 3) with hq
  have hp : IsPrimitiveRoot q 3 := exp_two_pi_div_three
  have hv := isValue_sl2_of_pow_twelve_of_isSurgery_unknot
    (show q ^ 12 = 1 by rw [show 12 = 3 * 4 from rfl, pow_mul, hp.pow_eq_one, one_pow])
    (by rw [pow_succ, hp.pow_eq_one, one_mul]; exact hp.ne_one (by norm_num))
    (by rw [hp.pow_eq_one]; norm_num) (-4) h
  rw [zpow_mul, show q ^ (3 : ℤ) = 1 by exact_mod_cast hp.pow_eq_one, hp.pow_eq_one] at hv
  norm_num at hv
  exact hv

/-- `S¹ × S²`, with any orientation, has the invariant `8` of `sl₂` at every level over a
primitive cube root of unity: the sum of the squares of the quantum dimensions over the box. -/
theorem isValue_sl2_circleSphere_of_pow_twelve (h12 : ζ ^ 12 = 1) (h4 : ζ ^ 4 ≠ 1)
    (h3 : ζ ^ 3 ≠ -1)
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsValue (typeA 1) ζ (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 8 := by
  have hlev := FurtherTheory.Sl2LevelThree.isStrongKirbyLevel_sl2_of_pow_twelve h12 h4 h3
  obtain ⟨N, ρ, col, w₀, hρ⟩ := (isStrongKirbyLevel_iff.1 hlev).2.2.1
  refine ⟨hlev, N, ρ, col, w₀, 1, [], hρ, Braid.isClosureSurgery_nil_one_circleSphere o, ?_⟩
  have hcl : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk [] 0) := by
    obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
    refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
      fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
    rw [ReshetikhinTuraev.linkingMatrix_nil]
    rfl
  rw [surgeryValue_nil_one, kirbyValue_unknot_sl2_of_pow_twelve h12 h4 hρ hcl]
  norm_num

/-- `S¹ × S²`, with any orientation, has the invariant `8` of `sl₂` at the level
`exp (π i / 6)`. -/
theorem isValue_sl2_twelfth_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsValue (typeA 1) (Complex.exp (Real.pi * Complex.I / 6))
      (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 8 := by
  obtain ⟨h12, h4, h3, -⟩ := exp_pi_div_six
  exact isValue_sl2_circleSphere_of_pow_twelve h12 h4
    (by rw [h3]; intro e; simpa using congrArg Complex.re e) o

/-- The invariant at `ξ` depends on the root `ζ` of `ξ`: at the cube root of unity
`ξ = exp (2 π i / 3)` the lens space `L(4, 1)` has the value `1 + i`, read at the level
`exp (π i / 6)`, and the value `1`, read at the level `exp (2 π i / 3)`. -/
theorem isValueAt_sl2_cubeRoot_lens :
    letI := Quaternion.fact_finrank_euclideanSpace_four
    letI := Quaternion.fact_finrank_eq_three_add_one
    IsValueAt (typeA 1) (Complex.exp (2 * Real.pi * Complex.I / 3))
        (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) (1 + Complex.I) ∧
      IsValueAt (typeA 1) (Complex.exp (2 * Real.pi * Complex.I / 3))
        (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) 1 :=
  ⟨(isValueAt_typeA_one_iff _ _).2 ⟨_, exp_pi_div_six.2.2.2, isValue_sl2_twelfth_lens⟩,
    (isValueAt_typeA_one_iff _ _).2 ⟨_,
      by rw [pow_succ, exp_two_pi_div_three.pow_eq_one, one_mul], isValue_sl2_cubeRoot_lens⟩⟩

/-- `S¹ × S²` has the value `8` at the cube root of unity `exp (2 π i / 3)`. -/
theorem isValueAt_sl2_cubeRoot_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsValueAt (typeA 1) (Complex.exp (2 * Real.pi * Complex.I / 3))
      (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 8 :=
  (isValueAt_typeA_one_iff _ _).2 ⟨_, exp_pi_div_six.2.2.2, isValue_sl2_twelfth_circleSphere o⟩

end Twelfth

end Lie

end WRT

namespace Supplements.WRTLie

open WRT.Lie QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum
open scoped Manifold ContDiff

/-- The fourth roots `ζ = exp (2 π i / (8 k + 4))` and `i ζ` of `ξ = exp (2 π i / (2 k + 1))`, as in
§8.4.5 of Habiro and Lê: for even `k` the second is not a strong Kirby level of `sl₂`, and no
manifold has an invariant there.  For `k = 1` it is a level, as it has odd order. -/
theorem not_isValue_sl2_I_mul {k : ℕ} (hk : Even k) (h0 : k ≠ 0) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (8 * k + 4))
    ζ ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (2 * k + 1)) ∧ (Complex.I * ζ) ^ 4 = ζ ^ 4 ∧
      ¬ IsStrongKirbyLevel (typeA 1) (Complex.I * ζ) ∧
        ¬ IsValue (typeA 1) (Complex.I * ζ) M o z := by
  intro ζ
  have hc : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
  have hcop : (k + 1).Coprime (4 * k + 2) := by
    obtain ⟨m, rfl⟩ := hk
    refine (Nat.isCoprime_iff_coprime).1 ⟨1 - 4 * m, m, ?_⟩
    push_cast
    ring
  have hord : orderOf (Complex.I * ζ) = 4 * k + 2 := by
    have e : Complex.I * ζ =
        Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) / (4 * k + 2 : ℕ))) := by
      nth_rw 1 [← Complex.exp_pi_div_two_mul_I]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      rw [show 8 * (k : ℂ) + 4 = 4 * (2 * k + 1) by ring,
        show 4 * (k : ℂ) + 2 = 2 * (2 * k + 1) by ring]
      field_simp
      ring
    rw [e]
    exact (Complex.isPrimitiveRoot_exp_of_coprime _ _ (by omega) hcop).eq_orderOf.symm
  have hn := not_isStrongKirbyLevel_sl2_of_orderOf (ζ := Complex.I * ζ) (by rw [hord]; omega)
    (by rw [hord]; omega)
  refine ⟨?_, by rw [mul_pow, Complex.I_pow_four, one_mul], hn, fun h => hn h.1⟩
  rw [← Complex.exp_nat_mul, show 8 * (k : ℂ) + 4 = 4 * (2 * k + 1) by ring]
  congr 1
  push_cast
  field_simp

section Quotient

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂ) {N n : ℕ}
  (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ))
  (col : Fin N → I → ℤ) (w₀ : List I)

/-- The quotient (180) of Habiro and Lê for a colour `Ω` and the closure of the braid word `w`. -/
noncomputable def surgeryQuotient (Ω : (I → ℤ) → RatFunc ℂ) (w : List (Fin (n - 1) × Bool)) : ℂ :=
  let J {n : ℕ} (w : List (Fin (n - 1) × Bool)) : ℂ :=
    IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w
  let B := (ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)
  J w / (J (n := 2) [(0, true)] ^ B.posInertia * J (n := 2) [(0, false)] ^ B.negInertia)

/-- The invariant at the level `ζ` is the quotient (180) for the source's colour: the coefficient at
a dominant weight with coordinates less than `2 r D` is the invariant of the unknot coloured by that
module, and the others vanish. -/
theorem isValue_iff_surgeryQuotient {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} :
    let D := (AddSubgroup.closure (Set.range C.simpleRoot)).index
    let P : Set (I → ℤ) :=
      {μ | C.IsDominant μ ∧ ∀ i, μ i < 2 * (orderOf (ζ ^ (2 * D)) : ℤ) * (D : ℤ)}
    IsValue C ζ M o z ↔ ∃ Ω : (I → ℤ) → RatFunc ℂ,
      (∀ μ, (μ ∈ P → IsLinkValue C ratParam
          (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (fun _ => μ) (Ω μ)) ∧ (μ ∉ P → Ω μ = 0)) ∧
      IsStrongKirbyColor C ζ Ω ∧
      ∃ (N : ℕ)
        (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
          Matrix (Fin N) (Fin N) (RatFunc ℂ))
        (col : Fin N → I → ℤ) (w₀ : List I) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsHighestWeightSum C ratParam ρ col ∧ C.IsLongestWord w₀ ∧
          Function.support Ω ⊆ Set.range col ∧ Braid.IsClosureSurgery w M o ∧
          z = surgeryQuotient C ζ ρ col w₀ Ω w :=
  isValue_iff_unknot

end Quotient

end Supplements.WRTLie

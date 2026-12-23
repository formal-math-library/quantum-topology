/-
Tests for the quantum invariant of a coloured framed link.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumInvariant.HighestWeightSum
import Canon.Lemmas.QuantumInvariant.StateSum
import Canon.Lemmas.QuantumInvariant.SlotWeight
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.WeightModule
import Mathlib.RingTheory.SimpleModule.Basic
import Canon.RootSystem.ReducedWord.Sanity
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.QuantumInvariant.Sl3Module
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.QuantumInvariant.TwoColour
import Canon.Lemmas.QuantumInvariant.LinkValueLimit
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.ModuleIndependence
import Canon.Lemmas.QuantumInvariant.RightTrefoilValue
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Braid.BraidedClosure
import Canon.RootSystem.Alcove
import Canon.Lemmas.Knot.Isotopy

/-!
# Tests for `QuantumInvariant.IsLinkValue`

Throughout `s` is a unit of a field that is not a root of unity, and `v = s ^ D`.

* Values: the unknot with the framing `0`, coloured by the module of dimension two of quantum
  `sl₂`, has the value `v + v⁻¹`, the quantum dimension, in particular over `ℚ(X)` with `s = X`,
  the setting of the source; coloured by the trivial module of any Cartan datum of finite type
  it has the value `1`; the empty link has the value `1` and no other value.
* Rank two: the unknot with the framing `0`, coloured by the vector module of quantum `sl₃`, has
  the value `v² + 1 + v⁻²` with `v = s ^ 3`; the determinant of the Cartan matrix of `A₂` is `3`
  and the sum of its positive roots is twice the sum of the simple roots.
* Framings and chirality: for the module of dimension two of quantum `sl₂`, the unknot with the
  framing `1` or `-1` has the value `s ^ 3 (v + v⁻¹)` or `s ^ (-3) (v + v⁻¹)`, so a change of the
  framing by `1` multiplies the value by the twist scalar `v ^ (λ, λ + 2ρ) = s ^ 3`; the left
  trefoil with the framing `-3` has the value `s⁻⁷ + s⁻³ + s - s⁹`, which tells it from its
  mirror image.
* The framing law: for every Cartan datum, every framed link and every colouring, raising the
  framing of one component by `1` multiplies the value by the twist scalar `v ^ (μ, μ + 2ρ)` of
  the colour `μ` of that component, and lowering it by `1` divides the value by this scalar.
  So the unknot with the framing `f` coloured by the module `V_k` of quantum `sl₂` has the only
  value `s ^ (f k (k + 2)) [k + 1]`.
* Several components: the positive Hopf link with the framings `0`, `0`, both components coloured
  by the module of dimension two of quantum `sl₂`, has the value `s⁶ + s² + s⁻² + s⁻⁶`.
* Two colours: the same Hopf link with the module of dimension two on one component and the
  trivial module on the other has the value `v + v⁻¹`; on two unlinked unknots with the framings
  `1` and `0` these two colours give `s ^ 3 (v + v⁻¹)`, and `v + v⁻¹` when they are exchanged:
  each colour goes with its own component.
* Every colour of quantum `sl₂`: the unknot with the framing `0` coloured by the module `V_k`, of
  dimension `k + 1`, has the value `v ^ (-k) + v ^ (-k + 2) + ⋯ + v ^ k`, the quantum integer
  `[k + 1]`.
* The value at `X = 1` (Proposition 8.3 of Habiro and Lê): over `ℚ(X)` with `s = X`, every value
  of every coloured framed link takes at `X = 1` the product of the dimensions of the colours:
  for quantum `sl₂` the product of the `wt c + 1`, and for a Cartan datum of finite type the
  product of the numbers of basis vectors of the blocks of the colours.
* Existence: every link of `ℝ³`, framed by the writhes of a closed braid diagram, has a value
  for the module of dimension two of quantum `sl₂`, by Alexander's theorem.  For every Cartan
  datum of finite type, a framed link in the 3-sphere, with any integer framings, has a value
  exactly when all its colours are dominant weights, and then it has exactly one.
* One value (the invariance theorem of Reshetikhin and Turaev): a coloured framed link has at
  most one value, for every Cartan datum, all colours of the components and every unit `s`; the
  value does not depend on the braid word, on the module with its basis, or on the reduced word
  of the longest element.  So the values above of the unknot, with the framings `0`, `1` and
  `-1` and in every colour of quantum `sl₂` or the vector module of quantum `sl₃`, of the left
  trefoil, of the Hopf link with one or with two colours, and of the two unlinked unknots with
  two colours are their only values; the number `2` is not a value of the unknot coloured by
  the module of dimension two; and every framed link in the 3-sphere, with any integer
  framings, has exactly one value for every choice of colours of quantum `sl₂`.  The value of a
  link presented by a braid
  word is the state sum of that word, in any one sum of highest weight modules that contains
  the colours and along any reduced word of the longest element.
* Mirror images: the right trefoil with the framing `3` has the only value `s⁷ + s³ + s⁻¹ - s⁻⁹`,
  the value of the left trefoil with `s` replaced by `s⁻¹`.
* The values depend on the framed link only through the isotopy class of the underlying link and
  the framings.
* Non-examples: a Cartan datum that is not of finite type, such as the affine datum `A₁⁽¹⁾`,
  gives no value to any link; a link has no value unless all its colours are dominant weights;
  at a root of unity `s` no link has a value.

## Tests for the modules, `QuantumInvariant.IsLinkValue.IsHighestWeightSum`

* Examples: the trivial module is `V_0`; the module of dimension `2` of quantum `sl₂` is `V_1`.
  The modules are described by the matrices of the generators.
* The colour is forced: for `s` not a root of unity the module of dimension `2` of quantum
  `sl₂` is a highest weight sum only with the colour `1`.
* Non-examples: two copies of the trivial module with one colour; the module of dimension `2`
  with the colour of its lowest weight.
* Link with `QuantumGroup.IsHighestWeightModule`: a sum with a single colour `μ` is a simple
  module and a highest weight module of highest weight `C.weight μ`, and conversely.

## Tests for the state sum, `QuantumInvariant.IsLinkValue.braidValue`

Here the braiding is any matrix `c`, and the component `k` of the closed braid carries the
combination `∑ μ, ω k μ • V_μ`.

* General formulas: the empty link has the invariant `1`; the unknot with framing `0` has the
  weighted trace of `K_{-2ρ}`; the unknots with framing `±1` and the Hopf link have the traces
  of the braiding, of its inverse and of its square against `K_{-2ρ} ⊗ K_{-2ρ}`, a component
  being weighted once.
* The slot of a component: when `K_{-2ρ}` preserves the colours and the matrix in the place of
  the braiding exchanges them, the weight of a component may be read at any of its slots; for
  a matrix that does not exchange the colours it is read at the first slot.
* Three strands: a letter acts on its two slots and is the identity on the third, and the first
  letter of a word acts first.  With the flip as the braiding, on a module on which `K_{-2ρ}` acts
  by the identity, the closure of `σ₀ σ₁`, one unknot, has the dimension of the module.
* Values for the module `V_1` of dimension `2` of quantum `sl₂`, with `v = s ^ 2`: the unknot
  has `v + v⁻¹`, the unknots with framing `±1` have `s ^ (±3) (v + v⁻¹)`, and the Hopf link has
  `v³ + v + v⁻¹ + v⁻³`.  On three strands the closure of `σ₀ σ₁` has `s ^ 6 (v + v⁻¹)`, that of
  `σ₀ σ₁⁻¹` has `v + v⁻¹` again, and those of `σ₀` and of `σ₁` have `s ^ 3 (v + v⁻¹) ^ 2`.
-/

namespace QuantumGroup

open QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- A module of dimension `1` on which every `E_i` and `F_i` acts by zero and every `K_μ` by the
identity, the trivial module, is the irreducible module of highest weight `0`. -/
theorem isHighestWeightSum_of_trivial
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin 1) (Fin 1) K)
    (hE : ∀ i, ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0)
    (hK : ∀ μ, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) = 1) :
    IsHighestWeightSum C s ρ (fun _ => 0) :=
  isHighestWeightSum_of_map_K_eq_one C s ρ hE hK

/-- The trivial module exists for every Cartan datum: a module of dimension `1` on which every
`E_i` and `F_i` acts by zero and every `K_μ` by the identity. -/
theorem exists_isHighestWeightSum_trivial :
    ∃ ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin 1) (Fin 1) K,
      (∀ i, ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0) ∧
      (∀ i, ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) = 0) ∧
      (∀ μ, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) = 1) ∧
      IsHighestWeightSum C s ρ (fun _ => 0) :=
  ⟨trivialRep C s 1, trivialRep_E C s 1, trivialRep_F C s 1, trivialRep_K C s 1,
    isHighestWeightSum_of_trivial C s _ (trivialRep_E C s 1) (trivialRep_K C s 1)⟩

/-- Two copies of the trivial module with the same colour are not a sum of irreducible highest
weight modules, one for each colour: the block of the colour is not irreducible. -/
theorem not_isHighestWeightSum_of_trivial_two
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin 2) (Fin 2) K)
    (hE : ∀ i, ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0)
    (hF : ∀ i, ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) = 0)
    (hK : ∀ μ, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) = 1) :
    ¬ IsHighestWeightSum C s ρ (fun _ => 0) :=
  not_isHighestWeightSum_of_map_K_eq_one_two C s ρ hE hF hK

section Link

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (μ : I → ℤ)

/-- A sum with a single colour `μ` is the same as a simple module that is a highest weight
module of highest weight `C.weight μ`, for the module structure on column vectors given by the
matrices. -/
theorem isHighestWeightSum_const_iff :
    IsHighestWeightSum C s ρ (fun _ => μ) ↔
      IsSimpleModule (Uq K (s ^ C.index) (RootDatum.rootLattice C)) (RepModule (columnRep ρ)) ∧
        IsHighestWeightModule (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ))
          (C.weight μ) :=
  isHighestWeightSum_const_iff_isSimpleModule C s ρ μ

end Link

end General

section Weyl

variable {K : Type*} [Field K] (s : Kˣ)
  (ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K)

/-- For `s ^ 4 ≠ 1` quantum `sl₂` (the Cartan datum `A₁`, with `v = s ^ 2`) has a module of
dimension `2` with basis `e_0`, `e_1` in which `E e_1 = e_0`, `F e_0 = e_1` and
`K_μ e_0 = v ^ (μ 0) e_0`, `K_μ e_1 = v ^ (-μ 0) e_1`, and this module is the irreducible module
of highest weight `1`. -/
theorem exists_isHighestWeightSum_sl2 (hs : (s : K) ^ 4 ≠ 1) :
    ∃ σ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
        Matrix (Fin 2) (Fin 2) K,
      σ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0] ∧
      σ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0] ∧
      (∀ μ : Fin 1 →₀ ℤ, σ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) ∧
      IsHighestWeightSum (typeA 1) s σ (fun _ _ => 1) :=
  ⟨weylRep s 1 hs, weylRep_one_E s hs 0, weylRep_one_F s hs 0, weylRep_one_K s hs,
    isHighestWeightSum_weylRep_one s hs⟩

/-- In a module of quantum `sl₂` of dimension `2` with `E e_1 = e_0`, `E e_0 = 0` and
`K_μ e_0 = v ^ (μ 0) e_0`, a singular vector that is not zero is a multiple of `e_0`, and if it
has the weight `m` then `s ^ (2 * m - 2) = 1`. -/
theorem pow_eq_one_of_isHighestWeightSum_sl2
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (m : ℤ) (h : IsHighestWeightSum (typeA 1) s ρ (fun _ _ => m)) : s ^ (2 * m - 2) = 1 :=
  zpow_eq_one_of_isHighestWeightSum_typeA_one s ρ hE hK m h

/-- The module of dimension `2` of quantum `sl₂` is not a highest weight sum with the colour
`-1`, the weight of its lowest weight vector `e_1`: that vector is not singular. -/
theorem not_isHighestWeightSum_sl2_neg (hs : (s : K) ^ 4 ≠ 1)
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) :
    ¬ IsHighestWeightSum (typeA 1) s ρ (fun _ _ => -1) := by
  intro h
  have h4 := pow_eq_one_of_isHighestWeightSum_sl2 s ρ hE hK (-1) h
  apply hs
  have h5 : s ^ (4 : ℤ) = 1 := by
    have e : (4 : ℤ) = -(2 * (-1) - 2) := by norm_num
    rw [e, zpow_neg, h4, inv_one]
  have h6 := congrArg (fun x : Kˣ => (x : K)) h5
  simpa using h6

/-- For `s` not a root of unity, the module of dimension `2` of quantum `sl₂` can be coloured
only by `1`: the colour is the highest weight. -/
theorem eq_one_of_isHighestWeightSum_sl2 (hs' : ∀ k : ℤ, k ≠ 0 → s ^ k ≠ 1)
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (m : ℤ) (h : IsHighestWeightSum (typeA 1) s ρ (fun _ _ => m)) : m = 1 := by
  by_contra hm
  exact hs' (2 * m - 2) (fun h0 => hm (by omega))
    (pow_eq_one_of_isHighestWeightSum_sl2 s ρ hE hK m h)

end Weyl

end QuantumGroup

namespace QuantumInvariant

namespace IsLinkValue

namespace Sanity

open QuantumGroup QuantumGroup.CartanDatum

open scoped Manifold

/-- No positive power of a unit of a field that is not a root of unity is `1`. -/
theorem val_pow_ne_one {K : Type*} [Field K] (s : Kˣ) (hs : ¬ IsOfFinOrder s) (n : ℕ)
    (hn : n ≠ 0) : (s : K) ^ n ≠ 1 := fun h =>
  hs (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, Units.ext (by simpa using h)⟩)

/-- The quantum invariant of the unknot with the framing `0` for `sl₂` and its module of
dimension two.  The Cartan datum `typeA 1` has the Cartan matrix `(2)` and the symmetrizer `1`,
and the unknot is the round circle; for a unit `s` that is not a root of unity the invariant has
the value `v + v⁻¹` with `v = s ^ 2`, the quantum dimension of the module. -/
theorem isLinkValue_unknot_typeA_one_standard {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    (typeA 1).cartan = !![2] ∧ (∀ i, (typeA 1).d i = 1) ∧
      (∀ t, Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  refine ⟨by decide, fun _ => rfl, fun t => rfl, ?_⟩
  obtain ⟨σ, -, -, hK, hσ⟩ := exists_isHighestWeightSum_sl2 s (val_pow_ne_one s hs 4 (by norm_num))
  refine ⟨hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
    Braid.isFramedClosure_nil_unknot, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0],
    ReducedWordSanity.typeA1_isLongestWord, ?_⟩
  rw [braidValue_nil_one, hK]
  simp [twoRho_typeA_one, Fin.sum_univ_two, add_comm]

/-- The setting of the source: over the field `ℚ(X)` of rational functions, with the
indeterminate `X` for `s`, so that `v = X ^ 2`, the unknot with the framing `0` coloured by the
module of dimension two of quantum `sl₂` has the value `X ^ 2 + X ^ (-2)`, the quantum dimension
`v + v⁻¹`. -/
theorem isLinkValue_unknot_typeA_one_ratFunc :
    IsLinkValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => 1) ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) + (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ)) := by
  have hX : ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← zpow_natCast] at h1
    exact hn.ne' (by exact_mod_cast ratFuncX_zpow_eq_one n h1)
  simpa using (isLinkValue_unknot_typeA_one_standard _ hX).2.2.2

/-- If the unit `s` is not a root of unity, neither is the parameter `s ^ 2` of quantum `sl₂`,
written with the determinant `2` of the Cartan matrix. -/
theorem typeA_one_param_pow_ne_one {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (n : ℕ) (hn : n ≠ 0) :
    (s ^ (typeA 1).index) ^ n ≠ 1 := by
  intro h
  rw [index_typeA_one] at h
  refine val_pow_ne_one s hs (2 * n) (by omega) ?_
  have h' := congrArg Units.val h
  simpa [pow_mul] using h'

/-- A change of the framing by `1`.  The unknot with the framing `1`, coloured by the module of
dimension two of quantum `sl₂`, has the value `s ^ 3 (v + v⁻¹)` with `v = s ^ 2`, for a unit
`s` that is not a root of unity: the value `v + v⁻¹` for the framing `0` times the twist scalar
`v ^ (λ, λ + 2ρ) = v ^ (3 / 2)` of the module. -/
theorem isLinkValue_unknot_typeA_one_framing_one {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    IsLinkValue (typeA 1) s
      (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => 1)
      (((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K))) := by
  obtain ⟨σ, hE, hF, hK, hσ⟩ :=
    exists_isHighestWeightSum_sl2 s (val_pow_ne_one s hs 4 (by norm_num))
  exact ⟨hs, 2, [(0, true)], fun _ => ReshetikhinTuraev.Component.mk _ 0,
    Braid.isFramedClosure_singleton_unknot true, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0],
    ReducedWordSanity.typeA1_isLongestWord,
    (braidValue_typeA_one_pos_kink hE hF hK (typeA_one_param_pow_ne_one s hs) _
      (if_pos ⟨0, rfl, rfl⟩)).symm⟩

/-- A change of the framing by `-1`.  The unknot with the framing `-1`, coloured by the module
of dimension two of quantum `sl₂`, has the value `s ^ (-3) (v + v⁻¹)` with `v = s ^ 2`, for a
unit `s` that is not a root of unity. -/
theorem isLinkValue_unknot_typeA_one_framing_neg_one {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    IsLinkValue (typeA 1) s
      (⟨Knot.unknot.toSphere, fun _ => -1⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => 1)
      (((s ^ (-3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K))) := by
  obtain ⟨σ, hE, hF, hK, hσ⟩ :=
    exists_isHighestWeightSum_sl2 s (val_pow_ne_one s hs 4 (by norm_num))
  exact ⟨hs, 2, [(0, false)], fun _ => ReshetikhinTuraev.Component.mk _ 0,
    Braid.isFramedClosure_singleton_unknot false, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0],
    ReducedWordSanity.typeA1_isLongestWord,
    (braidValue_typeA_one_neg_kink hE hF hK (typeA_one_param_pow_ne_one s hs) _
      (if_pos ⟨0, rfl, rfl⟩)).symm⟩

/-- The left trefoil, the knot `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`, with
the framing `-3` and coloured by the module of dimension two of quantum `sl₂`, has the value
`s⁻⁷ + s⁻³ + s - s⁹`, for a unit `s` that is not a root of unity.  With `q = s ^ 4` this is
`q ^ (-7/4) + q ^ (-3/4) + q ^ (1/4) - q ^ (9/4)`; the mirror image has the value with `s`
replaced by `s⁻¹`. -/
theorem isLinkValue_leftTrefoil_typeA_one {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    (∀ t, Knot.leftTrefoil 0 t =
        !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t),
          Real.sin (3 * t)]) ∧
      IsLinkValue (typeA 1) s
        (⟨Knot.leftTrefoil.toSphere, fun _ => -3⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1)
        (((s ^ (-7 : ℤ) : Kˣ) : K) + ((s ^ (-3 : ℤ) : Kˣ) : K) + (s : K) -
          ((s ^ (9 : ℤ) : Kˣ) : K)) := by
  refine ⟨fun t => rfl, ?_⟩
  obtain ⟨σ, hE, hF, hK, hσ⟩ :=
    exists_isHighestWeightSum_sl2 s (val_pow_ne_one s hs 4 (by norm_num))
  exact ⟨hs, 2, [(0, false), (0, false), (0, false)],
    fun _ => ReshetikhinTuraev.Component.mk _ 0,
    Braid.isFramedClosure_leftTrefoil, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0],
    ReducedWordSanity.typeA1_isLongestWord,
    (braidValue_typeA_one_neg_cube hE hF hK (typeA_one_param_pow_ne_one s hs) _
      (if_pos ⟨0, rfl, rfl⟩)).symm⟩

/-- The quantum invariant of the positive Hopf link with the framings `0`, `0` for `sl₂`, both
components coloured by the module of dimension two.  The link is the closed braid of the word
`σ₀ σ₀` on two strands, whose two components pass through the slots `0` and `1`; for a unit `s`
that is not a root of unity the invariant has the value `s⁶ + s² + s⁻² + s⁻⁶`, that is
`v³ + v + v⁻¹ + v⁻³` with `v = s ^ 2`, and not the product `(v + v⁻¹)²` of the values of two
unlinked unknots. -/
theorem isLinkValue_hopf_typeA_one {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    ∃ hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
          ((id : Fin 2 → Fin 2) c) k,
      IsLinkValue (typeA 1) s
        (⟨(Braid.ClosedBraid.closedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) id
            hf).toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        (fun _ _ => 1)
        (((s ^ (6 : ℤ) : Kˣ) : K) + ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) +
          ((s ^ (-6 : ℤ) : Kˣ) : K)) := by
  obtain ⟨σ, hE, hF, hK, hσ⟩ :=
    exists_isHighestWeightSum_sl2 s (val_pow_ne_one s hs 4 (by norm_num))
  refine ⟨Braid.existsUnique_sameCycle_sq, hs, 2, [(0, true), (0, true)],
    fun c => ReshetikhinTuraev.Component.mk _ c,
    Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq, 2, σ, fun _ _ => 1, hσ,
    fun c => ⟨0, rfl⟩, [0], ReducedWordSanity.typeA1_isLongestWord, ?_⟩
  rw [braidValue_typeA_one_sq hE hF hK (typeA_one_param_pow_ne_one s hs) _
    (if_pos ⟨0, rfl, rfl⟩) (if_pos ⟨1, rfl, rfl⟩)]

/-- Rank two.  The unknot with the framing `0` coloured by the vector module of quantum `sl₃`,
of highest weight the first fundamental weight, has the value `v² + 1 + v⁻²` with `v = s ^ 3`,
the quantum dimension of the module: the Cartan datum `typeA 2` has the Cartan matrix of rows
`(2, -1)` and `(-1, 2)`, of determinant `3`, and `2ρ` is twice the sum of the simple roots. -/
theorem isLinkValue_unknot_typeA_two_vector {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    (typeA 2).cartan = !![2, -1; -1, 2] ∧ (typeA 2).index = 3 ∧
      IsLinkValue (typeA 2) s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => ![1, 0])
        (((s ^ (6 : ℤ) : Kˣ) : K) + 1 + ((s ^ (-6 : ℤ) : Kˣ) : K)) := by
  refine ⟨by decide, index_typeA_two, hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
    Braid.isFramedClosure_nil_unknot, 3, vectorRep s (val_pow_ne_one s hs 6 (by norm_num)),
    fun _ => ![1, 0], ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨Pi.single 0 1, ?_,
      fun b h => absurd rfl h, isWeightVector_single_vectorRep s _ 0,
      isSingular_single_vectorRep s _⟩, fun y hy _ t _ => exists_vectorRep_mulVec_eq s _ y hy t⟩⟩,
    fun c => ⟨0, rfl⟩, [0, 1, 0], ReducedWordSanity.typeA2_isLongestWord, ?_⟩
  · exact fun h => one_ne_zero (α := K) (by simpa using congrFun h 0)
  · rw [braidValue_nil_one, vectorRep_K_neg_twoRho]
    simp [Fin.sum_univ_three]
    ring

/-- Every link has a value.  For a link `κ` of `ℝ³` with `m` components there are framings of
the components, their writhes in a closed braid diagram of `κ`, with which the image of `κ` in
the 3-sphere, all components coloured by the module of dimension two of quantum `sl₂`, has a
value, for every unit `s` that is not a root of unity: by Alexander's theorem every link is
isotopic to a closed braid. -/
theorem exists_isLinkValue_typeA_one {K : Type*} [Field K] (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    {m : ℕ} (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (fr : Fin m → ℤ) (x : K),
      IsLinkValue (typeA 1) s
        (⟨κ.toSphere, fr⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (fun _ _ => 1) x := by
  obtain ⟨σ, -, -, -, hσ⟩ :=
    exists_isHighestWeightSum_sl2 s (val_pow_ne_one s hs 4 (by norm_num))
  obtain ⟨κ₁, h01, hbr⟩ := κ.exists_isotopic_braided
  obtain ⟨n, β, w, L₀, -, ⟨f, hf⟩, hiso⟩ := Braid.IsBraided.exists_isClosure hbr
  exact ⟨fun c => ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
      (ReshetikhinTuraev.Component.mk w (f c)), _, hs, n, w,
    fun c => ReshetikhinTuraev.Component.mk w (f c),
    ⟨f, L₀, hf, ((hiso.trans h01.symm).toSphere).symm, fun _ => rfl, fun _ => rfl⟩, 2, σ,
    fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0], ReducedWordSanity.typeA1_isLongestWord, rfl⟩

/-- The quantum invariant of the unknot with the framing `0` coloured by the trivial module, of
highest weight `0`, of a Cartan datum of finite type has the value `1`, for every unit `s` that
is not a root of unity. -/
theorem isLinkValue_unknot_zero {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (hC : C.IsFiniteType) (s : Kˣ) (hs : ¬ IsOfFinOrder s) :
    IsLinkValue C s
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => 0) (1 : K) := by
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  obtain ⟨ρ, -, -, hK, hρ⟩ := exists_isHighestWeightSum_trivial C s (K := K)
  refine ⟨hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
    Braid.isFramedClosure_nil_unknot, 1, ρ, fun _ => 0, hρ, fun c => ⟨0, rfl⟩, w₀, hw₀, ?_⟩
  rw [braidValue_nil_one, hK]
  simp

/-- A link has a value of the quantum invariant only for a Cartan datum with a longest word:
the braiding is built along a reduced word of the longest element of the Weyl group. -/
theorem exists_isLongestWord_of_isLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (x : K) (hx : IsLinkValue C s L wt x) :
    ∃ w₀ : List I, C.IsLongestWord w₀ := by
  obtain ⟨-, n, w, e, -, N, ρ, col, -, -, w₀, hw₀, -⟩ := hx
  exact ⟨w₀, hw₀⟩

/-- A link has a value of the quantum invariant only for a Cartan datum of finite type, the
Cartan datum of a semisimple Lie algebra: only then does the Weyl group have a longest
element. -/
theorem isFiniteType_of_isLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (x : K) (hx : IsLinkValue C s L wt x) : C.IsFiniteType := by
  obtain ⟨w₀, hw₀⟩ := exists_isLongestWord_of_isLinkValue C s L wt x hx
  exact IsLongestWord.isFiniteType C hw₀

/-- At a root of unity no link has a value of the quantum invariant: if some positive power of
`s` is `1` in the field, nothing is a value.  The invariant is that of the quantum group at an
indeterminate. -/
theorem not_isLinkValue_of_pow_eq_one {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) (n : ℕ) (hn : n ≠ 0) (hs : (s : K) ^ n = 1) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (x : K) : ¬ IsLinkValue C s L wt x :=
  fun hx => val_pow_ne_one s hx.1 n hn hs

/-- For the affine Cartan datum `A₁⁽¹⁾`, with the Cartan matrix `(2, -2; -2, 2)`, whose Weyl
group is infinite, no framed link has a value of the quantum invariant. -/
theorem not_isLinkValue_affineA1 {K : Type*} [Field K] (s : Kˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → Fin 2 → ℤ) (x : K) :
    affineA1.cartan = !![2, -2; -2, 2] ∧ ¬ IsLinkValue affineA1 s L wt x :=
  ⟨by decide, fun hx => ReducedWordSanity.affineA1_no_longest
    (exists_isLongestWord_of_isLinkValue affineA1 s L wt x hx)⟩

/-- A link has a value of the quantum invariant only when its colours are dominant: every
colour `wt c` of a link with a value has nonnegative coordinates in the fundamental weights,
because it is the highest weight of a module of finite dimension of the quantum group at a
parameter that is not a root of unity. -/
theorem isDominant_of_isLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (x : K) (hx : IsLinkValue C s L wt x) (c : Fin m) :
    C.IsDominant (wt c) := by
  have hC : C.IsFiniteType := isFiniteType_of_isLinkValue C s L wt x hx
  obtain ⟨hs, n, w, e, -, N, ρ, col, hρ, hcol, -⟩ := hx
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1 := fun n hn h => by
    rw [← zpow_natCast, ← zpow_mul] at h
    refine hs (isOfFinOrder_iff_zpow_eq_one.2 ⟨C.index * n, ?_, h⟩)
    exact mul_ne_zero (C.index_ne_zero hC) (by exact_mod_cast hn)
  obtain ⟨a, ha⟩ := hcol c
  intro i
  rw [← ha]
  exact hρ.nonneg hq a i

/-- The values of the quantum invariant depend on the framed link only through the isotopy
class of the underlying link and the framings of the components. -/
theorem isLinkValue_of_isotopic {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (h : L'.toLink.IsotopicB L.toLink) (hf : L'.framing = L.framing) (wt : Fin m → I → ℤ) (x : K)
    (hx : IsLinkValue C s L wt x) : IsLinkValue C s L' wt x := by
  obtain ⟨hs, n, w, e, ⟨f, L₀, hcl, hiso, he, hfr⟩, rest⟩ := hx
  exact ⟨hs, n, w, e, ⟨f, L₀, hcl, h.trans hiso, he, fun c => by rw [hf]; exact hfr c⟩, rest⟩

/-- The empty link has the value `1`, and no other value, for every Cartan datum of finite type
and every unit `s` that is not a root of unity. -/
theorem isLinkValue_empty_iff {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (hC : C.IsFiniteType) (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (wt : Fin 0 → I → ℤ) (x : K) :
    IsLinkValue C s L wt x ↔ x = 1 := by
  constructor
  · rintro ⟨-, n, w, e, ⟨f, L₀, hcl, -, -, -⟩, N, ρ, col, -, -, w₀, hw₀, rfl⟩
    have hn : n = 0 := by
      by_contra hn
      obtain ⟨c, -, -⟩ := hcl.1 ⟨0, Nat.pos_of_ne_zero hn⟩
      exact c.elim0
    subst hn
    have hw : w = [] := by
      rcases w with _ | ⟨l, w⟩
      · rfl
      · exact l.1.elim0
    subst hw
    simp [braidValue, wordOp, powOp]
  · rintro rfl
    obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
    obtain ⟨ρ, -, -, -, hρ⟩ := exists_isHighestWeightSum_trivial C s (K := K)
    refine ⟨hs, 0, [], fun c => c.elim0,
      ⟨fun c => c.elim0, _,
        Braid.ClosedBraid.isClosedBraidFrom_closedBraid ([] : List (Fin (0 - 1) × Bool))
          (fun c : Fin 0 => c.elim0) fun k => k.elim0,
        Knot.Link.isotopic_of_zero _ _, fun c => c.elim0, fun c => c.elim0⟩,
      1, ρ, fun _ => 0, hρ, fun c => c.elim0, w₀, hw₀, ?_⟩
    simp [braidValue, wordOp, powOp]

/-- Two colours on the positive Hopf link with the framings `0`, `0`, the closed braid of the
word `σ₀ σ₀` on two strands: when the first component is coloured by the module of dimension two
of quantum `sl₂` and the second by the trivial module, the invariant has the value `v + v⁻¹`
with `v = s ^ 2`, the value of the first component alone, for a unit `s` that is not a root of
unity.  It is not the value `s⁶ + s² + s⁻² + s⁻⁶` of the link with the first colour on both
components, nor the value `1` with the trivial colour on both. -/
theorem isLinkValue_hopf_typeA_one_two_colours {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    ∃ hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
          ((id : Fin 2 → Fin 2) c) k,
      IsLinkValue (typeA 1) s
        (⟨(Braid.ClosedBraid.closedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) id
            hf).toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        ![fun _ => 1, fun _ => 0]
        (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  have hs4 : (s : K) ^ 4 ≠ 1 := val_pow_ne_one s hs 4 (by norm_num)
  have h10 : (fun _ => 1 : Fin 1 → ℤ) ≠ fun _ => 0 := fun h => one_ne_zero (congrFun h 0)
  refine ⟨Braid.existsUnique_sameCycle_sq, hs, 2, [(0, true), (0, true)],
    fun c => ReshetikhinTuraev.Component.mk _ c,
    Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq, 3, twoColourRep s hs4,
    twoColour, isHighestWeightSum_twoColourRep s hs4, fun c => ?_, [0],
    ReducedWordSanity.typeA1_isLongestWord, ?_⟩
  · fin_cases c
    · exact ⟨0, by funext j; simp [twoColour]⟩
    · exact ⟨2, by funext j; simp [twoColour]⟩
  · have h01 := Braid.component_mk_sq_ne
    rw [braidValue_twoColourRep_sq s hs4 (typeA_one_param_pow_ne_one s hs)]
    simp [Fin.exists_fin_two, h01, Ne.symm h01, h10, Ne.symm h10]

/-- Each colour goes with its own component.  The closed braid of the word `σ₀` on three
strands has two components, unlinked: an unknot with the framing `1`, through the slots `0` and
`1`, and an unknot with the framing `0`, through the slot `2`.  For a unit `s` that is not a
root of unity and `v = s ^ 2`: when the first is coloured by the module of dimension two of
quantum `sl₂` and the second by the trivial module, the invariant has the value
`s⁵ + s = s³ (v + v⁻¹)`, the twist scalar `s³` of the module times its quantum dimension; when
the colours are exchanged, it has the value `v + v⁻¹`. -/
theorem isLinkValue_kink_typeA_one_two_colours {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    ∃ hf : ∀ k : Fin 3, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true)] : List (Fin (3 - 1) × Bool))).SameCycle
          ((![0, 2] : Fin 2 → Fin 3) c) k,
      IsLinkValue (typeA 1) s
        (⟨(Braid.ClosedBraid.closedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2]
            hf).toSphere, ![1, 0]⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        ![fun _ => 1, fun _ => 0]
        (((s ^ (5 : ℤ) : Kˣ) : K) + (s : K)) ∧
      IsLinkValue (typeA 1) s
        (⟨(Braid.ClosedBraid.closedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2]
            hf).toSphere, ![1, 0]⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        ![fun _ => 0, fun _ => 1]
        (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  have hs4 : (s : K) ^ 4 ≠ 1 := val_pow_ne_one s hs 4 (by norm_num)
  have h10 : (fun _ => 1 : Fin 1 → ℤ) ≠ fun _ => 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨-, h20, -⟩ := Braid.component_mk_kink_three true
  have hval := isLinkValue_kink_three_twoColourRep s hs4 hs
    ReducedWordSanity.typeA1_isLongestWord
  refine ⟨Braid.existsUnique_sameCycle_kink_three true, hval _ (fun c => ?_) _ ?_,
    hval _ (fun c => ?_) _ ?_⟩
  · fin_cases c
    · exact ⟨0, by funext j; simp [twoColour]⟩
    · exact ⟨2, by funext j; simp [twoColour]⟩
  · rw [braidValue_twoColourRep_kink_three s hs4 (typeA_one_param_pow_ne_one s hs)]
    simp [Fin.exists_fin_two, h20, Ne.symm h20, h10, Ne.symm h10]
  · fin_cases c
    · exact ⟨2, by funext j; simp [twoColour]⟩
    · exact ⟨0, by funext j; simp [twoColour]⟩
  · rw [braidValue_twoColourRep_kink_three s hs4 (typeA_one_param_pow_ne_one s hs)]
    simp [Fin.exists_fin_two, h20, Ne.symm h20, h10, Ne.symm h10]

/-- Every colour of quantum `sl₂`: the unknot with the framing `0` coloured by the module `V_k`,
of dimension `k + 1`, has the value `v ^ (-k) + v ^ (-k + 2) + ⋯ + v ^ k` with `v = s ^ 2`, the
quantum integer `[k + 1]`, which is the quantum dimension of the module. -/
theorem isLinkValue_unknot_typeA_one_colour {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (k : ℕ) :
    IsLinkValue (typeA 1) s
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => (k : ℤ))
      (∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K)) :=
  QuantumInvariant.isLinkValue_unknot_typeA_one_colour s hs
    ReducedWordSanity.typeA1_isLongestWord k

/-- The value at `X = 1` for quantum `sl₂` (Proposition 8.3 of Habiro and Lê): over the field
`ℚ(X)`, with the indeterminate `X` for `s`, every value of the quantum invariant of every framed
link whose components are coloured by the modules `V_(wt c)` takes at `X = 1` the value
`∏ c, (wt c + 1)`, the product of the dimensions of the modules. -/
theorem eval_one_of_isLinkValue_typeA_one {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → Fin 1 → ℤ) (z : RatFunc ℚ)
    (h : IsLinkValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) L wt z) :
    RatFunc.eval (RingHom.id ℚ) 1 z = ∏ c, ((wt c 0 : ℚ) + 1) :=
  IsLinkValue.eval_one_typeA_one L wt z h

/-- The value at `X = 1` for a Cartan datum of finite type (Proposition 8.3 of Habiro and Lê):
over the field `ℚ(X)`, with the indeterminate `X` for `s`, a value of the quantum invariant of a
coloured framed link is computed in a sum of highest weight modules containing the colours, and
at `X = 1` it is the product over the components of the numbers of basis vectors of the blocks
of their colours, the dimensions of the modules `V_(wt c)`. -/
theorem eval_one_of_isLinkValue {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (z : RatFunc ℚ)
    (h : IsLinkValue C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) L wt z) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index)
        (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] Matrix (Fin N) (Fin N) (RatFunc ℚ))
      (col : Fin N → I → ℤ),
      IsLinkValue.IsHighestWeightSum C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ρ
        col ∧ (∀ c, ∃ a, col a = wt c) ∧
        RatFunc.eval (RingHom.id ℚ) 1 z = ∏ c, (Fintype.card {a // col a = wt c} : ℚ) :=
  IsLinkValue.eval_one C L wt z h

/-- A coloured framed link has at most one value of the quantum invariant, for every Cartan
datum, all colours of the components and every unit `s`: the value does not depend on the braid
word whose closure is the link, on the module and its basis, or on the reduced word of the
longest element.  This is the invariance theorem of Reshetikhin and Turaev. -/
theorem eq_of_isLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (z z' : K) (hz : IsLinkValue C s L wt z)
    (hz' : IsLinkValue C s L wt z') : z = z' :=
  hz.unique hz'

/-- With any colours on the components, the state sum of a braid word does not depend on the
module in which it is computed nor on the reduced word of the longest element: two sums of
highest weight modules that contain the colours, with their braidings along two reduced words,
give the same number.  So in a value of the quantum invariant only the braid word that presents
the link is left to choose. -/
theorem braidValue_eq_of_isHighestWeightSum_of_colours {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (C : CartanDatum I) (s : Kˣ) (hs : ¬ IsOfFinOrder s) {N N' : ℕ}
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K}
    {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N') (Fin N') K}
    {col : Fin N → I → ℤ} {col' : Fin N' → I → ℤ} (hρ : IsHighestWeightSum C s ρ col)
    (hρ' : IsHighestWeightSum C s ρ' col') {w₀ w₀' : List I} (hw₀ : C.IsLongestWord w₀)
    (hw₀' : C.IsLongestWord w₀') {m n : ℕ} (w : List (Fin (n - 1) × Bool))
    (e : Fin m → ReshetikhinTuraev.Component w) (wt : Fin m → I → ℤ)
    (hcol : ∀ c, ∃ a, col a = wt c) (hcol' : ∀ c, ∃ a, col' a = wt c) :
    braidValue C s ρ col (braiding C s ρ ρ w₀) w
        (fun k μ => if ∃ c, e c = k ∧ wt c = μ then 1 else 0) =
      braidValue C s ρ' col' (braiding C s ρ' ρ' w₀') w
        (fun k μ => if ∃ c, e c = k ∧ wt c = μ then 1 else 0) := by
  refine braidValue_eq_of_isHighestWeightSum C s ρ ρ'
    (pow_index_pow_ne_one C s hw₀.isFiniteType hs) hρ hρ' hw₀ hw₀' w _ fun k μ hμ => ?_
  by_cases h : ∃ c, e c = k ∧ wt c = μ
  · obtain ⟨c, -, rfl⟩ := h
    exact ⟨hcol c, hcol' c⟩
  · exact absurd (if_neg h) hμ

/-- A value of the quantum invariant may be computed in any one module: for a sum `ρ` of highest
weight modules that contains the colours of the link, and a reduced word `w₀` of the longest
element, `x` is a value of the coloured framed link exactly when `s` is not a root of unity and
`x` is the state sum in `ρ`, with the braiding along `w₀`, of some braid word whose closure is
the link. -/
theorem isLinkValue_iff_of_isHighestWeightSum {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (C : CartanDatum I) (s : Kˣ) {N : ℕ}
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K}
    {col : Fin N → I → ℤ} (hρ : IsHighestWeightSum C s ρ col) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (hcol : ∀ c, ∃ a, col a = wt c) (x : K) :
    IsLinkValue C s L wt x ↔ ¬ IsOfFinOrder s ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w),
        Braid.IsFramedClosure w L e ∧
          x = braidValue C s ρ col (braiding C s ρ ρ w₀) w fun k μ =>
            if ∃ c, e c = k ∧ wt c = μ then 1 else 0 := by
  constructor
  · rintro ⟨hs, n, w, e, hcl, N', ρ', col', hρ', hcol', w₀', hw₀', rfl⟩
    exact ⟨hs, n, w, e, hcl, braidValue_eq_of_isHighestWeightSum_of_colours C s hs hρ' hρ hw₀'
      hw₀ w e wt hcol' hcol⟩
  · rintro ⟨hs, n, w, e, hcl, hx⟩
    exact ⟨hs, n, w, e, hcl, N, ρ, col, hρ, hcol, w₀, hw₀, hx⟩

/-- The value of a link presented by a braid word is the state sum of the word: for a braid
word `w` whose closure is the framed link, a sum `ρ` of highest weight modules that contains the
colours and a reduced word `w₀` of the longest element, with `s` not a root of unity, `x` is a
value of the coloured framed link exactly when it is the state sum of `w` in `ρ` with the
braiding along `w₀`.  So the state sums of all the braid words that present one coloured framed
link, in all such modules, are one number. -/
theorem isLinkValue_iff_eq_braidValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) (hs : ¬ IsOfFinOrder s) {N : ℕ}
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K}
    {col : Fin N → I → ℤ} (hρ : IsHighestWeightSum C s ρ col) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (hcol : ∀ c, ∃ a, col a = wt c) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w)
    (hcl : Braid.IsFramedClosure w L e) (x : K) :
    IsLinkValue C s L wt x ↔
      x = braidValue C s ρ col (braiding C s ρ ρ w₀) w fun k μ =>
        if ∃ c, e c = k ∧ wt c = μ then 1 else 0 :=
  ⟨fun h => h.unique ⟨hs, n, w, e, hcl, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩,
    fun h => ⟨hs, n, w, e, hcl, N, ρ, col, hρ, hcol, w₀, hw₀, h⟩⟩

/-- The unknot with the framing `0` coloured by the module of dimension two of quantum `sl₂` has
the value `v + v⁻¹` with `v = s ^ 2` and no other value, for a unit `s` that is not a root of
unity. -/
theorem isLinkValue_unknot_typeA_one_iff {K : Type*} [Field K] (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (z : K) :
    IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) z ↔
      z = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) :=
  ⟨fun h => h.unique (isLinkValue_unknot_typeA_one_standard s hs).2.2.2,
    fun h => h ▸ (isLinkValue_unknot_typeA_one_standard s hs).2.2.2⟩

/-- The number `2`, the dimension of the module, is not a value of the unknot with the framing
`0` coloured by the module of dimension two of quantum `sl₂`, for any unit `s`: the value is the
quantum dimension `v + v⁻¹`, which is `2` only for `v = 1`. -/
theorem not_isLinkValue_unknot_typeA_one_two {K : Type*} [Field K] (s : Kˣ) :
    ¬ IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) (2 : K) := by
  intro h
  have hs : ¬ IsOfFinOrder s := h.1
  have h2 := (isLinkValue_unknot_typeA_one_iff s hs 2).1 h
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  refine val_pow_ne_one s hs 4 (by norm_num) ?_
  have h3 : (2 : K) = (s : K) ^ 2 + ((s : K) ^ 2)⁻¹ := by
    rw [h2, zpow_neg, Units.val_inv_eq_inv_val]
    norm_cast
  have h4 : ((s : K) ^ 2 - 1) ^ 2 = 0 := by
    field_simp at h3
    linear_combination -h3
  have h5 : (s : K) ^ 2 = 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
    linear_combination this
  calc (s : K) ^ 4 = ((s : K) ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h5]; ring

/-- A change of the framing by `1` is seen by the invariant: the unknot with the framing `1`
coloured by the module of dimension two of quantum `sl₂` has the value `s ^ 3 (v + v⁻¹)` with
`v = s ^ 2` and no other value, for a unit `s` that is not a root of unity; with the framing
`-1` it has the value `s ^ (-3) (v + v⁻¹)` and no other. -/
theorem isLinkValue_unknot_typeA_one_framing_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (z : K) :
    (IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) z ↔
      z = ((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K))) ∧
    (IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) z ↔
      z = ((s ^ (-3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K))) :=
  ⟨⟨fun h => h.unique (isLinkValue_unknot_typeA_one_framing_one s hs),
      fun h => h ▸ isLinkValue_unknot_typeA_one_framing_one s hs⟩,
    ⟨fun h => h.unique (isLinkValue_unknot_typeA_one_framing_neg_one s hs),
      fun h => h ▸ isLinkValue_unknot_typeA_one_framing_neg_one s hs⟩⟩

/-- The framing law.  Let `x` be a value of the quantum invariant of a framed link `L` with the
colours `wt`, for any Cartan datum.  Then the same link with the framing of the component `c`
raised by `1` has the value `x` times the twist scalar `v ^ (μ, μ + 2ρ)` of the colour
`μ = wt c` of that component, the unit `s` to the power `D (μ, μ + 2ρ)`, and no other value;
with the framing of the component `c` lowered by `1` it has the value `x` divided by the twist
scalar, and no other. -/
theorem isLinkValue_update_framing_iff {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] {C : CartanDatum I} {s : Kˣ} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {x : K} (h : IsLinkValue C s L wt x) (c : Fin m) (y : K) :
    (IsLinkValue C s ⟨L.toLink, Function.update L.framing c (L.framing c + 1)⟩ wt y ↔
        y = ((s ^ C.scaledWeightForm (wt c) (wt c + 2 • C.rho) : Kˣ) : K) * x) ∧
      (IsLinkValue C s ⟨L.toLink, Function.update L.framing c (L.framing c - 1)⟩ wt y ↔
        y = ((s ^ (-C.scaledWeightForm (wt c) (wt c + 2 • C.rho)) : Kˣ) : K) * x) := by
  have h1 := h.update_framing c 1
  have h2 := h.update_framing c (-1)
  rw [zpow_one] at h1
  rw [zpow_neg_one, ← zpow_neg, ← sub_eq_add_neg] at h2
  exact ⟨⟨fun h' => h'.unique h1, fun h' => h' ▸ h1⟩, ⟨fun h' => h'.unique h2, fun h' => h' ▸ h2⟩⟩

/-- The left trefoil with the framing `-3` coloured by the module of dimension two of quantum
`sl₂` has the value `s⁻⁷ + s⁻³ + s - s⁹` and no other value, for a unit `s` that is not a root
of unity. -/
theorem isLinkValue_leftTrefoil_typeA_one_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (z : K) :
    IsLinkValue (typeA 1) s
        (⟨Knot.leftTrefoil.toSphere, fun _ => -3⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) z ↔
      z = ((s ^ (-7 : ℤ) : Kˣ) : K) + ((s ^ (-3 : ℤ) : Kˣ) : K) + (s : K) -
        ((s ^ (9 : ℤ) : Kˣ) : K) :=
  ⟨fun h => h.unique (isLinkValue_leftTrefoil_typeA_one s hs).2,
    fun h => h ▸ (isLinkValue_leftTrefoil_typeA_one s hs).2⟩

/-- Chirality: the right trefoil, the knot
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)`, the mirror image of the left trefoil,
with the framing `3` and coloured by the module of dimension two of quantum `sl₂`, has the value
`s⁷ + s³ + s⁻¹ - s⁻⁹` and no other value, for a unit `s` that is not a root of unity: the value
of the left trefoil with the framing `-3`, with `s` replaced by `s⁻¹`. -/
theorem isLinkValue_rightTrefoil_typeA_one_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (z : K) :
    (∀ t, Knot.rightTrefoil 0 t =
        !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t),
          -Real.sin (3 * t)]) ∧
      (IsLinkValue (typeA 1) s
          (⟨Knot.rightTrefoil.toSphere, fun _ => 3⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (fun _ _ => 1) z ↔
        z = ((s ^ (7 : ℤ) : Kˣ) : K) + ((s ^ (3 : ℤ) : Kˣ) : K) + ((s ^ (-1 : ℤ) : Kˣ) : K) -
          ((s ^ (-9 : ℤ) : Kˣ) : K)) := by
  obtain ⟨σ, hE, hF, hK, hσ⟩ :=
    exists_isHighestWeightSum_sl2 s (val_pow_ne_one s hs 4 (by norm_num))
  have h : IsLinkValue (typeA 1) s
      (⟨Knot.rightTrefoil.toSphere, fun _ => 3⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => 1)
      (((s ^ (7 : ℤ) : Kˣ) : K) + ((s ^ (3 : ℤ) : Kˣ) : K) + ((s ^ (-1 : ℤ) : Kˣ) : K) -
        ((s ^ (-9 : ℤ) : Kˣ) : K)) :=
    ⟨hs, 2, [(0, true), (0, true), (0, true)], fun _ => ReshetikhinTuraev.Component.mk _ 0,
      Braid.isFramedClosure_rightTrefoil, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0],
      ReducedWordSanity.typeA1_isLongestWord,
      (braidValue_typeA_one_pos_cube hE hF hK (typeA_one_param_pow_ne_one s hs) _
        (if_pos ⟨0, rfl, rfl⟩)).symm⟩
  exact ⟨fun t => rfl, fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- Every colour of quantum `sl₂`: the unknot with the framing `0` coloured by the module `V_k`
has the quantum integer `[k + 1] = v ^ (-k) + v ^ (-k + 2) + ⋯ + v ^ k`, with `v = s ^ 2`, as
its only value, for a unit `s` that is not a root of unity. -/
theorem isLinkValue_unknot_typeA_one_colour_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (k : ℕ) (z : K) :
    IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => (k : ℤ)) z ↔
      z = ∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K) :=
  ⟨fun h => h.unique (isLinkValue_unknot_typeA_one_colour s hs k),
    fun h => h ▸ isLinkValue_unknot_typeA_one_colour s hs k⟩

/-- The unknot with any framing and any colour of quantum `sl₂`.  The unknot with the integer
framing `f` coloured by the module `V_k`, of dimension `k + 1`, has the value
`s ^ (f k (k + 2))` times the quantum integer `[k + 1]`, and no other value, for a unit `s` that
is not a root of unity: the quantum dimension `[k + 1]` for the framing `0`, times the twist
scalar `v ^ (λ, λ + 2ρ) = s ^ (k (k + 2))` of the module for each unit of the framing. -/
theorem isLinkValue_unknot_typeA_one_colour_framing_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (k : ℕ) (f : ℤ) (z : K) :
    IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => f⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => (k : ℤ)) z ↔
      z = ((s ^ (f * ((k : ℤ) * (k + 2))) : Kˣ) : K) *
        ∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K) := by
  have h := (isLinkValue_unknot_typeA_one_colour s hs k).of_framing fun _ => f
  have h1 : ∏ c : Fin 1, (s ^ IsKnotValue.scaledCasimir (typeA 1) (fun _ => (k : ℤ))) ^
      (f - (0 : ℤ)) = s ^ (f * ((k : ℤ) * (k + 2))) := by
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    rw [Fin.prod_univ_one, sub_zero, ← zpow_mul]
    congr 1
    simp [IsKnotValue.scaledCasimir, scaledWeightForm, hc, hd, Matrix.adjugate_fin_one,
      dotProduct, Matrix.mulVec, CartanDatum.rho]
    ring
  rw [h1] at h
  exact ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- Rank two: the unknot with the framing `0` coloured by the vector module of quantum `sl₃` has
the value `v² + 1 + v⁻²` with `v = s ^ 3` and no other value, for a unit `s` that is not a root
of unity. -/
theorem isLinkValue_unknot_typeA_two_vector_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (z : K) :
    IsLinkValue (typeA 2) s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => ![1, 0]) z ↔
      z = ((s ^ (6 : ℤ) : Kˣ) : K) + 1 + ((s ^ (-6 : ℤ) : Kˣ) : K) :=
  ⟨fun h => h.unique (isLinkValue_unknot_typeA_two_vector s hs).2.2,
    fun h => h ▸ (isLinkValue_unknot_typeA_two_vector s hs).2.2⟩

/-- Several components: the positive Hopf link with the framings `0`, `0`, both components
coloured by the module of dimension two of quantum `sl₂`, has the value `s⁶ + s² + s⁻² + s⁻⁶`
and no other value, for a unit `s` that is not a root of unity. -/
theorem isLinkValue_hopf_typeA_one_iff {K : Type*} [Field K] (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (z : K) :
    ∃ hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
          ((id : Fin 2 → Fin 2) c) k,
      (IsLinkValue (typeA 1) s
          (⟨(Braid.ClosedBraid.closedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
              id hf).toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
          (fun _ _ => 1) z ↔
        z = ((s ^ (6 : ℤ) : Kˣ) : K) + ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) +
          ((s ^ (-6 : ℤ) : Kˣ) : K)) := by
  obtain ⟨hf, h⟩ := isLinkValue_hopf_typeA_one s hs
  exact ⟨hf, fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- Two colours: the positive Hopf link with the framings `0`, `0`, the first component
coloured by the module of dimension two of quantum `sl₂` and the second by the trivial module,
has the value `v + v⁻¹` with `v = s ^ 2` and no other value, for a unit `s` that is not a root
of unity. -/
theorem isLinkValue_hopf_typeA_one_two_colours_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (z : K) :
    ∃ hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
          ((id : Fin 2 → Fin 2) c) k,
      (IsLinkValue (typeA 1) s
          (⟨(Braid.ClosedBraid.closedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
              id hf).toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
          ![fun _ => 1, fun _ => 0] z ↔
        z = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  obtain ⟨hf, h⟩ := isLinkValue_hopf_typeA_one_two_colours s hs
  exact ⟨hf, fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- Each colour goes with its own component, and the value is unique.  On the two unlinked
unknots with the framings `1` and `0`, the closed braid of the word `σ₀` on three strands, for a
unit `s` that is not a root of unity and `v = s ^ 2`: with the module of dimension two of
quantum `sl₂` on the first and the trivial module on the second the only value is `s⁵ + s`, and
with the colours exchanged the only value is `v + v⁻¹`. -/
theorem isLinkValue_kink_typeA_one_two_colours_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (z : K) :
    ∃ hf : ∀ k : Fin 3, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true)] : List (Fin (3 - 1) × Bool))).SameCycle
          ((![0, 2] : Fin 2 → Fin 3) c) k,
      (IsLinkValue (typeA 1) s
          (⟨(Braid.ClosedBraid.closedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2]
              hf).toSphere, ![1, 0]⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
          ![fun _ => 1, fun _ => 0] z ↔
        z = ((s ^ (5 : ℤ) : Kˣ) : K) + (s : K)) ∧
      (IsLinkValue (typeA 1) s
          (⟨(Braid.ClosedBraid.closedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2]
              hf).toSphere, ![1, 0]⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
          ![fun _ => 0, fun _ => 1] z ↔
        z = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  obtain ⟨hf, h1, h2⟩ := isLinkValue_kink_typeA_one_two_colours s hs
  exact ⟨hf, ⟨fun h' => h'.unique h1, fun h' => h' ▸ h1⟩,
    ⟨fun h' => h'.unique h2, fun h' => h' ▸ h2⟩⟩

/-- Every framed link has exactly one value, whatever the colours.  Every framed link in the
3-sphere, with any number of components and any integer framings, has exactly one value of the
quantum invariant for every choice of colours of quantum `sl₂`, the component `c` being
coloured by the module `V_(k c)` of dimension `k c + 1`, and for every unit `s` that is not a
root of unity: by Alexander's theorem the link is a closed braid, and kinks give the
framings. -/
theorem existsUnique_isLinkValue_typeA_one {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (k : Fin m → ℕ) :
    ∃! x : K, IsLinkValue (typeA 1) s L (fun c _ => (k c : ℤ)) x := by
  obtain ⟨n, w, e, hfc⟩ := L.exists_isFramedClosure
  obtain ⟨N, ρ, col, hρ, hrange, -⟩ :=
    exists_isHighestWeightSum_sl2_range s hs (Finset.univ.sup k + 1)
  have hcol : ∀ c, ∃ a, col a = fun _ => (k c : ℤ) := by
    intro c
    have hmem : (fun _ => (k c : ℤ)) ∈ Set.range col := by
      rw [hrange]
      have hle := Finset.le_sup (f := k) (Finset.mem_univ c)
      exact ⟨Int.natCast_nonneg _, by push_cast; omega⟩
    exact hmem
  have h : IsLinkValue (typeA 1) s L (fun c _ => (k c : ℤ))
      (braidValue (typeA 1) s ρ col (braiding (typeA 1) s ρ ρ [0]) w fun κ' μ =>
        if ∃ c, e c = κ' ∧ (fun _ => (k c : ℤ)) = μ then 1 else 0) :=
    ⟨hs, n, w, e, hfc, N, ρ, col, hρ, hcol, [0], ReducedWordSanity.typeA1_isLongestWord, rfl⟩
  exact ⟨_, h, fun y hy => hy.unique h⟩

/-- Existence in general.  For a Cartan datum of finite type and a unit `s` that is not a root
of unity, a framed link in the 3-sphere, with any integer framings, has a value of the quantum
invariant exactly when all its colours are dominant weights, and then it has exactly one: the
link is the framed closure of a braid word, and the simple highest weight modules of the
dominant weights are of finite dimension. -/
theorem exists_isLinkValue_iff_isDominant {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (C : CartanDatum I) (hC : C.IsFiniteType) (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) :
    ((∃ x : K, IsLinkValue C s L wt x) ↔ ∀ c, C.IsDominant (wt c)) ∧
      ((∀ c, C.IsDominant (wt c)) → ∃! x : K, IsLinkValue C s L wt x) :=
  ⟨⟨fun ⟨x, hx⟩ => isDominant_of_isLinkValue C s L wt x hx, exists_isLinkValue C s hC hs L wt⟩,
    existsUnique_isLinkValue C s hC hs L wt⟩

end Sanity

end IsLinkValue

end QuantumInvariant

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)
  (c : Matrix (ι × ι) (ι × ι) K)

/-- The empty link, the closure of the empty word on no strands, has the invariant `1`. -/
theorem braidValue_nil_zero
    (ω : ReshetikhinTuraev.Component ([] : List (Fin (0 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([] : List (Fin (0 - 1) × Bool)) ω = 1 := by
  simp [braidValue, wordOp, powOp]

/-- The unknot with framing `0`, the closure of the empty word on one strand, with the colour
`∑ μ, ω μ • V_μ`: the invariant is the trace of `K_{-2ρ}`, each basis vector `a` being weighted
by `ω (col a)`.  For `ω` the indicator of a weight `μ` it is the quantum dimension of `V_μ`. -/
theorem braidValue_nil_one_strand
    (ω : ReshetikhinTuraev.Component ([] : List (Fin (1 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([] : List (Fin (1 - 1) × Bool)) ω =
      ∑ a, ω (ReshetikhinTuraev.Component.mk [] 0) (col a) *
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a :=
  braidValue_nil_one C s ρ col c ω

/-- The two slots of the word `σ₀` on two strands lie on one component of its closure. -/
theorem component_pos_crossing :
    ReshetikhinTuraev.Component.mk ([(0, true)] : List (Fin (2 - 1) × Bool)) 1 =
      ReshetikhinTuraev.Component.mk ([(0, true)] : List (Fin (2 - 1) × Bool)) 0 := by
  decide

/-- The unknot with framing `1`, the closure of the word `σ₀` on two strands, with the colour
`∑ μ, ω μ • V_μ`: the invariant is the trace of `(K_{-2ρ} ⊗ K_{-2ρ}) c` over the tensor square,
each basis vector `a ⊗ b` being weighted once, by `ω (col a)`, since the two slots lie on one
component. -/
theorem braidValue_pos_crossing
    (ω : ReshetikhinTuraev.Component ([(0, true)] : List (Fin (2 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ a, ∑ b, ω (ReshetikhinTuraev.Component.mk [(0, true)] 0) (col a) *
        ∑ a', ∑ b', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) b b' *
            c (a', b') (a, b) :=
  braidValue_two_strands_singleton_true C s ρ col c ω

/-- The two slots of the word `σ₀⁻¹` on two strands lie on one component of its closure. -/
theorem component_neg_crossing :
    ReshetikhinTuraev.Component.mk ([(0, false)] : List (Fin (2 - 1) × Bool)) 1 =
      ReshetikhinTuraev.Component.mk ([(0, false)] : List (Fin (2 - 1) × Bool)) 0 := by
  decide

/-- The unknot with framing `-1`, the closure of the word `σ₀⁻¹` on two strands, with the colour
`∑ μ, ω μ • V_μ`: the invariant is the trace of `(K_{-2ρ} ⊗ K_{-2ρ}) c⁻¹` over the tensor square,
each basis vector `a ⊗ b` being weighted once, by `ω (col a)`. -/
theorem braidValue_neg_crossing
    (ω : ReshetikhinTuraev.Component ([(0, false)] : List (Fin (2 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ a, ∑ b, ω (ReshetikhinTuraev.Component.mk [(0, false)] 0) (col a) *
        ∑ a', ∑ b', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) b b' *
            c⁻¹ (a', b') (a, b) :=
  braidValue_two_strands_singleton_false C s ρ col c ω

/-- The two slots of the word `σ₀ σ₀` on two strands lie on different components of its
closure. -/
theorem component_hopf :
    ReshetikhinTuraev.Component.mk ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) 0 ≠
      ReshetikhinTuraev.Component.mk ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) 1 := by
  decide

/-- The Hopf link with framings `0`, the closure of the word `σ₀ σ₀` on two strands, with the
colours `∑ μ, ω k μ • V_μ` on its two components `k`: the invariant is the trace of
`(K_{-2ρ} ⊗ K_{-2ρ}) c c` over the tensor square, the basis vector `a ⊗ b` being weighted by
`ω k₀ (col a) * ω k₁ (col b)`. -/
theorem braidValue_hopf
    (ω : ReshetikhinTuraev.Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) →
      (I → ℤ) → K) :
    braidValue C s ρ col c ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ a, ∑ b, ω (ReshetikhinTuraev.Component.mk [(0, true), (0, true)] 0) (col a) *
        ω (ReshetikhinTuraev.Component.mk [(0, true), (0, true)] 1) (col b) *
        ∑ a', ∑ b', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) b b' *
            (c * c) (a', b') (a, b) :=
  braidValue_two_strands_true_true C s ρ col c ω

/-- The weight of a component may be read at any of its slots.  Let `K_{-2ρ}` preserve the
colours and let the matrix in the place of the braiding send the block of colours `(μ, ν)` of
the tensor square to the block `(ν, μ)`, as the braiding of a sum of highest weight modules
does.  Then for every choice `σ` of a slot on each component of the closure, the invariant is
the sum over the states `f` of the diagonal entries, the state `f` being weighted by the product
over the components `k` of `ω k (col (f (σ k)))`. -/
theorem braidValue_eq_sum_of_section
    (hρ : ∀ a b, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a b ≠ 0 →
      col a = col b)
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K)
    (σ : ReshetikhinTuraev.Component w → Fin n)
    (hσ : ∀ k, ReshetikhinTuraev.Component.mk w (σ k) = k) :
    braidValue C s ρ col c w ω =
      ∑ f : Fin n → ι, (∏ k, ω k (col (f (σ k)))) *
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) * wordOp c w :
          Matrix (Fin n → ι) (Fin n → ι) K) f f :=
  sum_first_slot_mul_eq_sum_section col hρ hc w ω σ hσ

/-- For a matrix that does not exchange the colours the slot matters, and the weight is read at
the first slot: with `K_{-2ρ}` acting by the identity and, in the place of the braiding, the
projection on `e_a ⊗ e_b`, the closure of `σ₀` on two strands has the weight of the colour of
`a`, whatever the colour of `b`. -/
theorem braidValue_pos_crossing_projection
    (hK : ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) = 1) (a b : ι)
    (ω : ReshetikhinTuraev.Component ([(0, true)] : List (Fin (2 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col (Matrix.of fun p q : ι × ι => if p = (a, b) ∧ q = (a, b) then 1 else 0)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ω (ReshetikhinTuraev.Component.mk [(0, true)] 0) (col a) :=
  braidValue_two_strands_singleton_true_projection C s ρ col hK a b ω

end General

section ThreeStrands

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- On three strands the letter `0` acts on the slots `0` and `1` and is the identity on the
slot `2`. -/
theorem siteOp_zero_three (X : Matrix (ι × ι) (ι × ι) K) (f g : Fin 3 → ι) :
    siteOp (n := 3) 0 X f g = if f 2 = g 2 then X (f 0, f 1) (g 0, g 1) else 0 :=
  siteOp_three_zero X f g

omit [Fintype ι] in
/-- On three strands the letter `1` acts on the slots `1` and `2` and is the identity on the
slot `0`. -/
theorem siteOp_one_three (X : Matrix (ι × ι) (ι × ι) K) (f g : Fin 3 → ι) :
    siteOp (n := 3) 1 X f g = if f 0 = g 0 then X (f 1, f 2) (g 1, g 2) else 0 :=
  siteOp_three_one X f g

/-- Two letters on three strands, `0` first and then `1`: the coefficient of
`e_x ⊗ e_y ⊗ e_z` in the image of `e_a ⊗ e_b ⊗ e_d` under `X₀` on the slots `0`, `1` followed
by `X₁` on the slots `1`, `2` is `∑ e, X₁ (y, z) (e, d) * X₀ (x, e) (a, b)`. -/
theorem siteOp_one_mul_siteOp_zero_three (X₀ X₁ : Matrix (ι × ι) (ι × ι) K) (x y z a b d : ι) :
    (siteOp (n := 3) 1 X₁ * siteOp (n := 3) 0 X₀) ![x, y, z] ![a, b, d] =
      ∑ e, X₁ (y, z) (e, d) * X₀ (x, e) (a, b) :=
  siteOp_three_one_mul_siteOp_three_zero X₀ X₁ x y z a b d

/-- The word `σ₀` on three strands acts on the slots `0` and `1` and is the identity on the
slot `2`. -/
theorem wordOp_three_strands_pos_zero (c : Matrix (ι × ι) (ι × ι) K) (x y z a b d : ι) :
    wordOp c ([(0, true)] : List (Fin (3 - 1) × Bool)) ![x, y, z] ![a, b, d] =
      if z = d then c (x, y) (a, b) else 0 := by
  simp only [wordOp, Matrix.one_mul, if_true]
  exact siteOp_zero_three c _ _

/-- The word `σ₁` on three strands acts on the slots `1` and `2` and is the identity on the
slot `0`. -/
theorem wordOp_three_strands_pos_one (c : Matrix (ι × ι) (ι × ι) K) (x y z a b d : ι) :
    wordOp c ([(1, true)] : List (Fin (3 - 1) × Bool)) ![x, y, z] ![a, b, d] =
      if x = a then c (y, z) (b, d) else 0 := by
  simp only [wordOp, Matrix.one_mul, if_true]
  exact siteOp_one_three c _ _

/-- The word `σ₀ σ₁` on three strands: the first letter acts first, on the slots `0` and `1`,
then `σ₁` acts on the slots `1` and `2`, each being the identity on the third slot. -/
theorem wordOp_three_strands_pos_pos (c : Matrix (ι × ι) (ι × ι) K) (x y z a b d : ι) :
    wordOp c ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) ![x, y, z] ![a, b, d] =
      ∑ e, c (y, z) (e, d) * c (x, e) (a, b) := by
  simp only [wordOp, Matrix.one_mul, if_true]
  exact siteOp_one_mul_siteOp_zero_three c c x y z a b d

/-- The word `σ₀ σ₁⁻¹` on three strands: the inverse letter acts by the inverse matrix. -/
theorem wordOp_three_strands_pos_neg (c : Matrix (ι × ι) (ι × ι) K) (x y z a b d : ι) :
    wordOp c ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool)) ![x, y, z] ![a, b, d] =
      ∑ e, c⁻¹ (y, z) (e, d) * c (x, e) (a, b) := by
  simp only [wordOp, Matrix.one_mul, if_true]
  exact siteOp_one_mul_siteOp_zero_three c c⁻¹ x y z a b d

end ThreeStrands

section Trivial

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- The unknot with framing `1` coloured by `t` times a module of dimension `1` on which
`K_{-2ρ}` acts by the identity, with the identity as the braiding, has the invariant `t`: the
colour of a component enters once, although the component runs through two slots. -/
theorem braidValue_pos_crossing_of_dim_one
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin 1) (Fin 1) K)
    (hK : ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) = 1)
    (col : Fin 1 → I → ℤ) (t : K) :
    braidValue C s ρ col 1 ([(0, true)] : List (Fin (2 - 1) × Bool)) (fun _ _ => t) = t := by
  rw [braidValue_pos_crossing, hK]
  simp

/-- The closure of `σ₀ σ₁` on three strands is one unknot.  On a module on which `K_{-2ρ}` acts
by the identity, with the flip `e_a ⊗ e_b ↦ e_b ⊗ e_a` as the braiding, the word permutes the
three factors cyclically; the invariant of the closure coloured by the whole module is the trace
of this permutation, the number of the basis vectors `e_a ⊗ e_a ⊗ e_a`: the dimension of the
module. -/
theorem braidValue_flip_three_strands {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (hK : ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) = 1)
    (col : ι → I → ℤ) :
    braidValue C s ρ col (Matrix.of fun p q : ι × ι => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0)
        ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (fun _ _ => 1) =
      Fintype.card ι :=
  braidValue_flip_three_strands_true_true C s ρ hK col

end Trivial

section Sl2

variable {K : Type*} [Field K] (s : Kˣ)
  (ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K)

/-- The braiding of the module of dimension `2` of quantum `sl₂` with itself, in the basis
`e_a ⊗ e_b` of the tensor square (`e_0` the highest weight vector), with `v = s ^ 2`:
`e_0 ⊗ e_0 ↦ s e_0 ⊗ e_0`, `e_1 ⊗ e_1 ↦ s e_1 ⊗ e_1`, `e_1 ⊗ e_0 ↦ s v⁻¹ e_0 ⊗ e_1` and
`e_0 ⊗ e_1 ↦ s v⁻¹ e_1 ⊗ e_0 + s (1 - v⁻²) e_0 ⊗ e_1`.  The entry at `p`, `q` is the
coefficient of `e_p` in the image of `e_q`. -/
def sl2Braiding : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun p q =>
    if p = q then
      if p.1 = p.2 then (s : K)
      else if p.1 = 0 then (s : K) * (1 - ((s ^ (-4 : ℤ) : Kˣ) : K)) else 0
    else if p.1 = q.2 ∧ p.2 = q.1 then ((s ^ (-1 : ℤ) : Kˣ) : K) else 0

/-- The unknot with framing `0` coloured by the module `V_1` of dimension `2` of quantum `sl₂`
has the invariant `v + v⁻¹`, the quantum dimension, where `v = s ^ 2`.  The module is given by
the action of the `K_μ`: `K_μ e_0 = v ^ (μ 0) e_0`, `K_μ e_1 = v ^ (-μ 0) e_1`. -/
theorem braidValue_sl2_unknot
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) c ([] : List (Fin (1 - 1) × Bool))
        (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) := by
  rw [braidValue_nil_one_strand, hK]
  simp [Fin.sum_univ_two, twoRho_typeA_one, add_comm]

/-- The unknot with framing `1` coloured by the module `V_1` of quantum `sl₂` has the invariant
`s ^ 3 (v + v⁻¹)`: a positive kink multiplies the invariant of `V_μ` by `v ^ ((μ, μ + 2ρ) / 2)`,
which for `μ = 1` is `v ^ (3 / 2) = s ^ 3`. -/
theorem braidValue_sl2_pos_kink
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (sl2Braiding s)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  rw [braidValue_pos_crossing, hK]
  simp [Fin.sum_univ_two, twoRho_typeA_one, sl2Braiding]
  have hs : (s : K) ≠ 0 := s.ne_zero
  field_simp
  ring

/-- The Hopf link with framings `0`, both components coloured by the module `V_1` of quantum
`sl₂`, has the invariant `v³ + v + v⁻¹ + v⁻³`, the quantum integer `[4]`, where `v = s ^ 2`. -/
theorem braidValue_sl2_hopf
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (sl2Braiding s)
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ((s ^ (6 : ℤ) : Kˣ) : K) + ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) +
        ((s ^ (-6 : ℤ) : Kˣ) : K) := by
  rw [braidValue_hopf, hK]
  simp [Fin.sum_univ_two, twoRho_typeA_one, sl2Braiding, Matrix.mul_apply,
    Fintype.sum_prod_type]
  have hs : (s : K) ≠ 0 := s.ne_zero
  field_simp
  ring

/-- The inverse of the braiding of the module of dimension `2` of quantum `sl₂`:
`e_0 ⊗ e_0 ↦ s⁻¹ e_0 ⊗ e_0`, `e_1 ⊗ e_1 ↦ s⁻¹ e_1 ⊗ e_1`, `e_0 ⊗ e_1 ↦ s⁻¹ v e_1 ⊗ e_0` and
`e_1 ⊗ e_0 ↦ s⁻¹ v e_0 ⊗ e_1 + s⁻¹ (1 - v²) e_1 ⊗ e_0`. -/
theorem sl2Braiding_inv :
    (sl2Braiding s)⁻¹ = Matrix.of fun p q : Fin 2 × Fin 2 =>
      if p = q then
        if p.1 = p.2 then ((s ^ (-1 : ℤ) : Kˣ) : K)
        else if p.1 = 1 then ((s ^ (-1 : ℤ) : Kˣ) : K) * (1 - ((s ^ (4 : ℤ) : Kˣ) : K)) else 0
      else if p.1 = q.2 ∧ p.2 = q.1 then (s : K) else 0 := by
  have hs : (s : K) ≠ 0 := s.ne_zero
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, sl2Braiding]
  field_simp
  ring

/-- The unknot with framing `-1` coloured by the module `V_1` of quantum `sl₂` has the
invariant `s ^ (-3) (v + v⁻¹)`. -/
theorem braidValue_sl2_neg_kink
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (sl2Braiding s)
        ([(0, false)] : List (Fin (2 - 1) × Bool))
        (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ((s ^ (-3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  rw [braidValue_neg_crossing, hK, sl2Braiding_inv]
  simp [Fin.sum_univ_two, twoRho_typeA_one]
  have hs : (s : K) ≠ 0 := s.ne_zero
  field_simp
  ring

/-- With every component coloured by the module `V_1` of quantum `sl₂` the weights of the
states are `1`, and the invariant of a closed braid on three strands is the trace of
`K_{-2ρ} ⊗ K_{-2ρ} ⊗ K_{-2ρ}` times the operator of the word. -/
theorem braidValue_sl2_three_strands (c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)
    (w : List (Fin (3 - 1) × Bool)) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) c w (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ∑ a, ∑ b, ∑ d, ∑ a', ∑ b', ∑ d',
        ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))
            a a' *
          ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))
            b b' *
          ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))
            d d' * wordOp c w ![a', b', d'] ![a, b, d] := by
  rw [braidValue, sum_fin_three_arrow]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_apply, sum_fin_three_arrow]
  simp [powOp, Fin.prod_univ_three]

/-- The closure of `σ₀ σ₁` on three strands is the unknot with framing `2`; coloured by the
module `V_1` of quantum `sl₂` it has the invariant `s ^ 6 (v + v⁻¹)`, two positive kinks. -/
theorem braidValue_sl2_three_strands_pos_pos
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (sl2Braiding s)
        ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool))
        (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ((s ^ (6 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  rw [braidValue_sl2_three_strands, hK]
  simp only [wordOp_three_strands_pos_pos]
  simp [Fin.sum_univ_two, twoRho_typeA_one, sl2Braiding]
  have hs : (s : K) ≠ 0 := s.ne_zero
  field_simp
  ring

/-- The closure of `σ₀ σ₁⁻¹` on three strands is the unknot with framing `0`; coloured by the
module `V_1` of quantum `sl₂` it has the invariant `v + v⁻¹` of the closure of the empty word
on one strand: the two kinks of opposite sign cancel. -/
theorem braidValue_sl2_three_strands_pos_neg
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (sl2Braiding s)
        ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))
        (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) := by
  rw [braidValue_sl2_three_strands, hK]
  simp only [wordOp_three_strands_pos_neg, sl2Braiding_inv]
  simp [Fin.sum_univ_two, twoRho_typeA_one, sl2Braiding]
  have hs : (s : K) ≠ 0 := s.ne_zero
  field_simp
  ring

/-- The closure of `σ₀` on three strands is the unknot with framing `1` next to an unknot with
framing `0`; coloured by the module `V_1` of quantum `sl₂` it has the product
`s ^ 3 (v + v⁻¹) * (v + v⁻¹)` of their invariants. -/
theorem braidValue_sl2_three_strands_pos_zero
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (sl2Braiding s)
        ([(0, true)] : List (Fin (3 - 1) × Bool))
        (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) *
        (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  rw [braidValue_sl2_three_strands, hK]
  simp only [wordOp_three_strands_pos_zero]
  simp [Fin.sum_univ_two, twoRho_typeA_one, sl2Braiding]
  have hs : (s : K) ≠ 0 := s.ne_zero
  field_simp
  ring

/-- The closure of `σ₁` on three strands is an unknot with framing `0` next to the unknot with
framing `1`: the letter `1` acts on the slots `1` and `2`, and the invariant is the same
product. -/
theorem braidValue_sl2_three_strands_pos_one
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (sl2Braiding s)
        ([(1, true)] : List (Fin (3 - 1) × Bool))
        (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
      ((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) *
        (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  rw [braidValue_sl2_three_strands, hK]
  simp only [wordOp_three_strands_pos_one]
  simp [Fin.sum_univ_two, twoRho_typeA_one, sl2Braiding]
  have hs : (s : K) ≠ 0 := s.ne_zero
  field_simp
  ring

/-- For `s ^ 4 ≠ 1` there is a module of quantum `sl₂` as in the tests above, so they are not
empty: with `K_μ e_0 = v ^ (μ 0) e_0`, `K_μ e_1 = v ^ (-μ 0) e_1`, and its unknot with framing
`0` has the invariant `v + v⁻¹`. -/
theorem exists_braidValue_sl2_unknot (hs : (s : K) ^ 4 ≠ 1) :
    ∃ σ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
        Matrix (Fin 2) (Fin 2) K,
      (∀ μ : Fin 1 →₀ ℤ,
        σ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
          !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)]) ∧
      braidValue (typeA 1) s σ (fun _ _ => 1) (sl2Braiding s) ([] : List (Fin (1 - 1) × Bool))
          (fun _ μ => if μ = fun _ => 1 then 1 else 0) =
        ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) :=
  ⟨weylRep s 1 hs, weylRep_one_K s hs, braidValue_sl2_unknot s _ (weylRep_one_K s hs) _⟩

end Sl2

end QuantumInvariant

/-
Tests for the comultiplication of the stated skein algebra of the bigon.
-/
import Canon.Skein.Bigon.Comultiplication
import Canon.Lemmas.Skein.BigonComultiplication
import Canon.Lemmas.Skein.BigonComultiplicationExists
import Canon.Lemmas.Skein.BigonComultiplicationEndWeight
import Canon.Lemmas.Skein.F9

/-!
# Tests for `Skein.Bigon.IsComultiplication`

That the stated skein algebra of the bigon has a comultiplication is a case of the splitting
theorem, which is proved for this cut, and that it is the quantum coordinate ring
`O_{q²}(SL(2))` is a theorem of the sources; the tests look at what the notion says, at the
comultiplication that exists, and at what it gives with such an isomorphism.

* The two tensor squares: `Skein.Bigon.IsComultiplication.pair R A` sends `x ⊗ y` to the pure
  tensor of `x` and `y`, is bijective, and the order of the two factors matters.
* The formula: `Δ` is a comultiplication exactly when it sends the class of every stated tangle
  that is vertically transverse to the middle line to the sum, over the lifts of the tangle to
  the two halves, of the class of the left piece tensor the class of the right piece; for the
  empty tangle the sum is `1 ⊗ 1`.  The comultiplications are the coproducts of
  `Skein.Bigon.IsCoproduct`, read in the tensor product of two factors.
* Values: `Δ α_{η, μ}` is the sum over `ν` of `α_{η, ν} ⊗ α_{ν, μ}`, and on the four single
  arcs `Δ` is the comultiplication of the entries of a matrix.
* Existence: over every commutative ring and for every parameter there is a comultiplication,
  and it has these values.
* With nothing assumed, over the field with nine elements at `r = i`: the map `x ↦ x ⊗ 1` is not
  a comultiplication, and there is a comultiplication which, followed by the exchange of the two
  factors, is not one; linear forms on the skein module tell the tensors apart.
* With an isomorphism onto `O_{q²}(SL(2))` that sends the single arcs to the generators: the
  comultiplication is unique, the isomorphism carries it to the comultiplication of
  `O_{q²}(SL(2))`, it is coassociative, it satisfies the two counit laws for the transported
  counit, and it is injective.  Over a non-trivial ring the map `x ↦ x ⊗ 1` is not a
  comultiplication, and the comultiplication is not cocommutative: followed by the exchange of
  the two factors it is not a comultiplication, so the order of the two halves matters.
-/

namespace Skein

namespace ComultiplicationSanity

open scoped Manifold TensorProduct

open Set Bigon QuantumGroup

/-! ### The two tensor squares -/

section Pair

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The identification of the two tensor squares sends `x ⊗ y` to the pure tensor with `x` at
the index `0`, the left half, and `y` at the index `1`, the right half. -/
theorem pair_tmul (x y : A) :
    IsComultiplication.pair R A (x ⊗ₜ[R] y) = PiTensorProduct.tprod R ![x, y] :=
  IsComultiplication.pair_tmul x y

/-- The identification of the two tensor squares is an isomorphism: it is bijective, and a
homomorphism `e` in the other direction with `e (x ⊗ y) = x ⊗ y` is its inverse. -/
theorem pair_bijective :
    Function.Bijective (IsComultiplication.pair R A) ∧
      ∀ e : (⨂[R] _ : Fin 2, A) →ₐ[R] A ⊗[R] A,
        (∀ x y, e (PiTensorProduct.tprod R ![x, y]) = x ⊗ₜ[R] y) →
        (∀ z, e (IsComultiplication.pair R A z) = z) ∧
          ∀ w, IsComultiplication.pair R A (e w) = w :=
  ⟨IsComultiplication.pair_bijective, fun e he =>
    ⟨IsComultiplication.apply_pair e he, IsComultiplication.pair_apply e he⟩⟩

/-- **The order of the two factors matters.**  Over the integers, for the idempotents `(1, 0)`
and `(0, 1)` of `ℤ × ℤ`, the tensors `x ⊗ y` and `y ⊗ x` have different images. -/
theorem pair_tmul_ne :
    IsComultiplication.pair ℤ (ℤ × ℤ) (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ)) ≠
      IsComultiplication.pair ℤ (ℤ × ℤ) (((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) :=
  IsComultiplication.pair_tmul_ne

end Pair

/-! ### The formula -/

section Formula

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The comultiplication in terms of the cut.**  A homomorphism of algebras `Δ` from the
stated skein algebra of the bigon to the tensor product of two copies of it is a
comultiplication exactly when it sends the class of every stated tangle that is vertically
transverse to the middle line `{1/2} × ℝ` to the sum, over the lifts of the tangle to the two
halves, of the class of the left piece tensor the class of the right piece.  The lifts
correspond to the states at the points where the tangle meets the middle line. -/
theorem isComultiplication_iff
    {Δ : StatedSkein orientation R r →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r} :
    IsComultiplication R r Δ ↔
      ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        T.IsVerticallyTransverse {w | (w.1 : ℝ) = 1 / 2} →
        Δ (StatedSkein.mk orientation R r T) =
          ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half T,
            StatedSkein.mk orientation R r (T₀ 0) ⊗ₜ[R] StatedSkein.mk orientation R r (T₀ 1) :=
  Bigon.isComultiplication_iff

/-- **The formula at the empty tangle.**  The empty tangle has one lift to the two halves, the
pair of empty tangles, and the sum over its lifts is `1 ⊗ 1`, the unit of the tensor product:
the formula agrees with the fact that a homomorphism of algebras keeps the unit. -/
theorem sum_lifts_empty :
    ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ),
      StatedSkein.mk orientation R r (T₀ 0) ⊗ₜ[R] StatedSkein.mk orientation R r (T₀ 1) =
        1 :=
  finsum_lifts_empty_tmul

/-- **The comultiplications are the coproducts.**  Let `e` be a homomorphism of algebras from
the tensor square indexed by the two halves to the tensor product of two factors with
`e (x ⊗ y) = x ⊗ y`.  A homomorphism `ρ` with values in the tensor square indexed by the two
halves is a coproduct of the bigon (`Skein.Bigon.IsCoproduct`) exactly when `e ∘ ρ` is a
comultiplication; and there is a comultiplication exactly when there is a coproduct. -/
theorem isComultiplication_comp_iff
    (e : (⨂[R] _ : Fin 2, StatedSkein orientation R r) →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r)
    (he : ∀ x y, e (PiTensorProduct.tprod R ![x, y]) = x ⊗ₜ[R] y) :
    (∀ ρ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
      IsComultiplication R r (e.comp ρ) ↔ IsCoproduct R r ρ) ∧
    ((∃ Δ : StatedSkein orientation R r →ₐ[R]
        StatedSkein orientation R r ⊗[R] StatedSkein orientation R r,
      IsComultiplication R r Δ) ↔
      ∃ ρ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
        IsCoproduct R r ρ) :=
  ⟨fun _ => Bigon.isComultiplication_comp_iff e he,
    ⟨fun ⟨_, hΔ⟩ => ⟨_, hΔ⟩, fun ⟨_, hρ⟩ => ⟨_, (Bigon.isComultiplication_comp_iff e he).2 hρ⟩⟩⟩

end Formula

/-! ### Values -/

section Values

variable {R : Type*} [CommRing R] {r : Rˣ}
  {Δ : StatedSkein orientation R r →ₐ[R]
    StatedSkein orientation R r ⊗[R] StatedSkein orientation R r}

/-- **The comultiplication of parallel arcs.**  A comultiplication sends the element `α_{η, μ}`
of `n` parallel arcs, with the states `η` on the left edge and `μ` on the right edge, to the
sum, over the states `ν` of the `n` points on the middle line, of `α_{η, ν} ⊗ α_{ν, μ}`: the
left pieces, which keep the states `η`, are in the first factor. -/
theorem comul_arcs (hΔ : IsComultiplication R r Δ) {n : ℕ} (η μ : Fin n → ℤˣ) :
    Δ (arcs R r η μ) = ∑ ν : Fin n → ℤˣ, arcs R r η ν ⊗ₜ[R] arcs R r ν μ :=
  hΔ.apply_arcs η μ

/-- **The comultiplication of a single arc** is that of the entries of a matrix:
`Δ α_{s t} = α_{s +} ⊗ α_{+ t} + α_{s -} ⊗ α_{- t}`. -/
theorem comul_arcs_single (hΔ : IsComultiplication R r Δ) (s t : ℤˣ) :
    Δ (arcs R r ![s] ![t]) =
      arcs R r ![s] ![1] ⊗ₜ[R] arcs R r ![1] ![t] +
        arcs R r ![s] ![-1] ⊗ₜ[R] arcs R r ![-1] ![t] :=
  hΔ.apply_arcs_single s t

end Values

/-! ### Existence -/

section Existence

/-- **The comultiplication exists**, over every commutative ring and for every parameter: the
state sum of the cut of the bigon along its middle line is well defined on the stated skein
algebra, which is the splitting theorem for this cut.  It is a homomorphism of algebras with
the values of the source on parallel arcs, `Δ α_{η, μ} = ∑_ν α_{η, ν} ⊗ α_{ν, μ}`, and on the
four single arcs it is the comultiplication of the entries of a matrix. -/
theorem exists_isComultiplication (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Δ : StatedSkein orientation R r →ₐ[R]
        StatedSkein orientation R r ⊗[R] StatedSkein orientation R r,
      IsComultiplication R r Δ ∧
        (∀ (n : ℕ) (η μ : Fin n → ℤˣ),
          Δ (arcs R r η μ) = ∑ ν : Fin n → ℤˣ, arcs R r η ν ⊗ₜ[R] arcs R r ν μ) ∧
        ∀ s t : ℤˣ, Δ (arcs R r ![s] ![t]) =
          arcs R r ![s] ![1] ⊗ₜ[R] arcs R r ![1] ![t] +
            arcs R r ![s] ![-1] ⊗ₜ[R] arcs R r ![-1] ![t] := by
  obtain ⟨Δ, hΔ⟩ := Bigon.exists_isComultiplication R r
  exact ⟨Δ, hΔ, fun n η μ => hΔ.apply_arcs η μ, fun s t => hΔ.apply_arcs_single s t⟩

end Existence

/-! ### What a comultiplication cannot be, with nothing assumed -/

section NineElements

/-- **Not every homomorphism is a comultiplication.**  Over the field with nine elements, for
the unit `i` with `i² = -1`, the homomorphism `x ↦ x ⊗ 1` is not a comultiplication of the stated
skein algebra of the bigon: a comultiplication sends the arc `α₊₋` to
`α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`, and a product of two linear forms on the skein module, with the values
`-i (s - t)` on the single arcs `α_{s t}` and `1` on the unit, does not vanish on `α₊₋ ⊗ 1` and
vanishes on that sum. -/
theorem not_isComultiplication_includeLeft_F9 :
    ¬ IsComultiplication F9 F9.i (Algebra.TensorProduct.includeLeft :
      StatedSkein orientation F9 F9.i →ₐ[F9]
        StatedSkein orientation F9 F9.i ⊗[F9] StatedSkein orientation F9 F9.i) :=
  Bigon.not_isComultiplication_includeLeft_of_three F9.three_eq_zero F9.i_sq

/-- **The order of the two halves matters.**  Over the field with nine elements, for the unit
`i`, there is a comultiplication of the stated skein algebra of the bigon, and followed by the
exchange of the two tensor factors, which puts the right pieces first, it is not a
comultiplication: the exchanged map sends `α₊₋` to `α₊₋ ⊗ α₊₊ + α₋₋ ⊗ α₊₋`, and two linear forms
on the skein module, with the values `-i (s - t)` and `s + t` on the single arcs `α_{s t}`, tell
this sum from `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`. -/
theorem exists_isComultiplication_not_comm_F9 :
    ∃ Δ : StatedSkein orientation F9 F9.i →ₐ[F9]
        StatedSkein orientation F9 F9.i ⊗[F9] StatedSkein orientation F9 F9.i,
      IsComultiplication F9 F9.i Δ ∧
        ¬ IsComultiplication F9 F9.i
          ((Algebra.TensorProduct.comm F9 (StatedSkein orientation F9 F9.i)
            (StatedSkein orientation F9 F9.i) : _ →ₐ[F9] _).comp Δ) := by
  obtain ⟨Δ, hΔ⟩ := Bigon.exists_isComultiplication F9 F9.i
  exact ⟨Δ, hΔ, hΔ.not_comm_of_three F9.three_eq_zero F9.i_sq⟩

end NineElements

/-! ### With an isomorphism onto the quantum coordinate ring -/

section OqSL2

variable {R : Type*} [CommRing R] {r : Rˣ}
  {Δ Δ' : StatedSkein orientation R r →ₐ[R]
    StatedSkein orientation R r ⊗[R] StatedSkein orientation R r}
  (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (arcs R r ![1] ![1]) = OqSL2.a ∧ φ (arcs R r ![1] ![-1]) = OqSL2.b ∧
    φ (arcs R r ![-1] ![1]) = OqSL2.c ∧ φ (arcs R r ![-1] ![-1]) = OqSL2.d)

include hφ in
/-- **The comultiplication is unique**, when the stated skein algebra of the bigon is isomorphic
to `O_{q²}(SL(2))` with the four single arcs going to the generators: two comultiplications
agree on the single arcs, which generate the algebra. -/
theorem eq_of_isComultiplication (hΔ : IsComultiplication R r Δ)
    (hΔ' : IsComultiplication R r Δ') : Δ = Δ' :=
  hΔ.eq φ hφ hΔ'

include hφ in
/-- **The bigon is the quantum group as a bialgebra.**  An algebra isomorphism `φ` onto
`O_{q²}(SL(2))` that sends the four single arcs to the generators `a`, `b`, `c`, `d` carries a
comultiplication of the bigon to the comultiplication of `O_{q²}(SL(2))`:
`(φ ⊗ φ) (Δ x) = Δ (φ x)`. -/
theorem algEquiv_comul (hΔ : IsComultiplication R r Δ) (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.map (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
        (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)) (Δ x) =
      OqSL2.comul (φ x) :=
  hΔ.map_algEquiv φ hφ x

include hφ in
/-- **The comultiplication is coassociative**: `(Δ ⊗ id) (Δ x) = (id ⊗ Δ) (Δ x)`, up to the
associativity of the tensor product. -/
theorem comul_coassoc (hΔ : IsComultiplication R r Δ) (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.assoc R R R (StatedSkein orientation R r) (StatedSkein orientation R r)
        (StatedSkein orientation R r)
        (Algebra.TensorProduct.map Δ (AlgHom.id R (StatedSkein orientation R r)) (Δ x)) =
      Algebra.TensorProduct.map (AlgHom.id R (StatedSkein orientation R r)) Δ (Δ x) :=
  hΔ.coassoc φ hφ x

include hφ in
/-- **The counit laws.**  For the counit `ε` of `O_{q²}(SL(2))` transported by `φ`, whose
value on a single arc is `1` if the two states are equal and `0` otherwise:
`(ε ⊗ id) (Δ x) = 1 ⊗ x` and `(id ⊗ ε) (Δ x) = x ⊗ 1`. -/
theorem comul_counit (hΔ : IsComultiplication R r Δ) (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.map
        (OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))
        (AlgHom.id R (StatedSkein orientation R r)) (Δ x) = 1 ⊗ₜ[R] x ∧
      Algebra.TensorProduct.map (AlgHom.id R (StatedSkein orientation R r))
        (OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))
        (Δ x) = x ⊗ₜ[R] 1 :=
  ⟨hΔ.counit_left φ hφ x, hΔ.counit_right φ hφ x⟩

include hφ in
/-- **The comultiplication is injective**, as the splitting homomorphism of the source is. -/
theorem comul_injective (hΔ : IsComultiplication R r Δ) : Function.Injective Δ :=
  hΔ.injective φ hφ

include hφ in
/-- **Not every homomorphism is a comultiplication.**  Over a non-trivial ring the
homomorphism `x ↦ x ⊗ 1` is not a comultiplication: by the left counit law the arc `α_{+ -}`,
which goes to the generator `b`, would be zero. -/
theorem not_isComultiplication_includeLeft [Nontrivial R] :
    ¬ IsComultiplication R r (Algebra.TensorProduct.includeLeft :
      StatedSkein orientation R r →ₐ[R]
        StatedSkein orientation R r ⊗[R] StatedSkein orientation R r) :=
  Bigon.not_isComultiplication_includeLeft φ hφ

include hφ in
/-- **The comultiplication is not cocommutative: the order of the two halves matters.**  Over a
non-trivial ring a comultiplication followed by the exchange of the two tensor factors, which
puts the right pieces first, is not a comultiplication: the comultiplication of the arc
`α_{+ +}` is `α_{+ +} ⊗ α_{+ +} + α_{+ -} ⊗ α_{- +}`, and `b ⊗ c ≠ c ⊗ b` in the tensor square
of `O_{q²}(SL(2))`. -/
theorem not_isComultiplication_comm [Nontrivial R] (hΔ : IsComultiplication R r Δ) :
    ¬ IsComultiplication R r
      ((Algebra.TensorProduct.comm R (StatedSkein orientation R r)
        (StatedSkein orientation R r) : _ →ₐ[R] _).comp Δ) :=
  hΔ.not_comm φ hφ

end OqSL2

end ComultiplicationSanity

end Skein

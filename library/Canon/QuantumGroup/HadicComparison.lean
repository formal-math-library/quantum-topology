/-
The homomorphism from the generic quantum group to the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.OfUq.FieldChange
import Canon.Lemmas.QuantumGroup.SemilinearExt
import Canon.Lemmas.QuantumGroup.UhIntegral.Transcendental
import Canon.QuantumGroup.AntipodeCop
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.UhHopf

/-!
# From `U_q(𝔤)` over `ℚ(q)` to the `h`-adic quantum group

The quantum group `U_q(𝔤)` over the field `ℚ(q)` of rational functions and the `h`-adic quantum
group `U_h(𝔤)` over the ring `k⟦h⟧` of power series are compared through the substitution
`q = e^h`: the field `ℚ(q)` embeds in the field of fractions of `k⟦h⟧`, the field of formal
Laurent series, by `q ↦ e^h`, and over that embedding `U_q(𝔤)` maps to the extension of scalars
of `U_h(𝔤)`, the generators `E_i`, `F_i` going to the generators of the same names and `K_i` to
`e^{h d_i H_i}`.

## Main definitions

* `QuantumGroup.Uq.IsHadicEmbedding.fieldHom k`: the homomorphism of fields
  `ℚ(q) → Frac k⟦h⟧` with `q ↦ e^h`.
* `QuantumGroup.Uq.toHadic.unique k C`: existence and uniqueness of the homomorphism.
* `QuantumGroup.Uq.toHadic k C`: the homomorphism `U_q(𝔤) → Frac k⟦h⟧ ⊗ U_h(𝔤)`.
* `QuantumGroup.Uq.IsHadicEmbedding k C φ`: the ring homomorphism `φ` is an embedding of
  `U_q(𝔤)` into the `h`-adic quantum group, an injective homomorphism of Hopf algebras over
  `q ↦ e^h` with `K_i ↦ e^{h d_i H_i}` that sends Lusztig's form into `U_h(𝔤)`.
-/

namespace QuantumGroup

open PowerSeries TensorProduct

namespace Uq

variable {I : Type*} (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)

/-- The homomorphism of fields from the field `ℚ(q)` of rational functions to the field of
fractions of the ring `k⟦h⟧` of power series, the field of formal Laurent series, that sends the
variable `q` to the exponential series `e^h`: a rational function `f / g` goes to
`f(e^h) / g(e^h)`, which makes sense because `e^h` is transcendental over `ℚ`. -/
noncomputable def IsHadicEmbedding.fieldHom : RatFunc ℚ →+* FractionRing k⟦X⟧ :=
  RatFunc.liftRingHom
    (Polynomial.aeval ((UhB.qFrac k 1 : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧)).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp
        (UhB.transcendental_qFrac k 1 (by rw [map_one]; exact one_ne_zero))))

variable {k}

/-- The homomorphism of fields sends the variable `q` to the image of `e^h`. -/
theorem IsHadicEmbedding.fieldHom_X :
    IsHadicEmbedding.fieldHom k RatFunc.X =
      ((UhB.qFrac k 1 : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) := by
  rw [IsHadicEmbedding.fieldHom, ← RatFunc.algebraMap_X,
    ← div_one (algebraMap (Polynomial ℚ) (RatFunc ℚ) _),
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)), RatFunc.liftRingHom_apply_div]
  simp

/-- The homomorphism of fields sends the generic parameter, as a unit, to the image of the unit
`e^h`. -/
theorem IsHadicEmbedding.map_fieldHom_genericParameter :
    Units.map (IsHadicEmbedding.fieldHom k : RatFunc ℚ →* FractionRing k⟦X⟧) (genericParameter ℚ) =
      UhB.qFrac k 1 := by
  ext
  rw [Units.coe_map, Units.val_mk0]
  exact IsHadicEmbedding.fieldHom_X

variable (k)

/-- Existence and uniqueness of the comparison homomorphism: the ring homomorphisms `φ` from
`U_q(𝔤)` over `ℚ(q)` to `Frac k⟦h⟧ ⊗ U_h(𝔤)` that are semilinear over the homomorphism of fields
`q ↦ e^h`, so `φ (c x) = c(e^h) φ x` for `c` in `ℚ(q)`, and have the values `φ E_i = 1 ⊗ E_i`,
`φ F_i = 1 ⊗ F_i` and `φ K_i = 1 ⊗ e^{h d_i H_i}` for every `i` form a type with exactly one
element.  That element is the change of the ground field of `U_q(𝔤)` along `q ↦ e^h` followed
by the comparison map `UhB.ofUq` from the quantum group over the field of fractions of `k⟦h⟧`
to the extension of scalars of `U_h(𝔤)`; it is the only one because `U_q(𝔤)` is generated over
`ℚ(q)` by the `E_i`, the `F_i` and the `K_i` with their inverses. -/
@[reducible]
noncomputable def toHadic.unique :
    Unique { φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1 //
      (∀ (c : RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)),
        φ (c • x) = IsHadicEmbedding.fieldHom k c • φ x) ∧
      ∀ i : I,
        φ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
            (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.E k C 1 i ∧
          φ (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
            (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.F k C 1 i ∧
          φ (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
            (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (UhB.K k C 1 i : UhB k C 1) } where
  default :=
    ⟨(UhB.ofUq k C 1 (by rw [map_one]; exact one_ne_zero)).toRingHom.comp
        (fieldChange (IsHadicEmbedding.fieldHom k) (genericParameter ℚ) (UhB.qFrac k 1)
          (RootDatum.rootLattice C) IsHadicEmbedding.map_fieldHom_genericParameter),
      UhB.ofUq_comp_fieldChange_smul _ _,
      fun i => ⟨UhB.ofUq_comp_fieldChange_E _ _ i, UhB.ofUq_comp_fieldChange_F _ _ i,
        UhB.ofUq_comp_fieldChange_K_single _ _ i⟩⟩
  uniq := fun φ =>
    (subsingleton_ringHom_rootLattice_of_semilinear (IsHadicEmbedding.fieldHom k) _ _ _).elim φ _

/-- The comparison homomorphism from the quantum group `U_q(𝔤)` over the field `ℚ(q)` of
rational functions, with generators `E_i`, `F_i` and `K_μ` for `μ` in the root lattice, to the
`h`-adic quantum group `U_h(𝔤)` over `k⟦h⟧` at `q = e^h` with its scalars extended to the field
of fractions of `k⟦h⟧`, which is the field of formal Laurent series in `h`: the ring
homomorphism `φ : U_q(𝔤) → Frac k⟦h⟧ ⊗ U_h(𝔤)` that

* is semilinear over the homomorphism of fields `ℚ(q) → Frac k⟦h⟧` with `q ↦ e^h`:
  `φ (c x) = c(e^h) φ x`;
* sends `K_i`, the generator `K_μ` of the simple root `μ = α_i`, to `1 ⊗ e^{h d_i H_i}`;
* sends `E_i` to `1 ⊗ E_i` and `F_i` to `1 ⊗ F_i`.

It is the element of `Uq.toHadic.unique`: there is exactly one ring homomorphism with these
properties.

See more: lyubashenko-invariants-mcg p.23
See more: lyubashenko-invariants-mcg p.23
Convention: the source's map is pinned down by the added images `E_i ↦ 1 ⊗ E_i`, `F_i ↦ 1 ⊗ F_i`; that it is injective (finite type) and a homomorphism of Hopf algebras (counit, coproduct, antipode, `Uq` carrying `Uq.bialgebraCop`) is proved of this one map; any Cartan datum and `k ⊇ ℚ` replace simple `𝔤`, `ℂ`. -/
noncomputable def toHadic :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1 :=
  (toHadic.unique k C).default.1

/-- An **embedding of `U_q(𝔤)` into the `h`-adic quantum group**: a ring homomorphism `φ` from
the quantum group `U_q(𝔤)` over `ℚ(q)` to `Frac k⟦h⟧ ⊗ U_h(𝔤)`, the `h`-adic quantum group at
`q = e^h` with scalars extended to the field of Laurent series, such that

* `φ` is injective;
* `φ` is semilinear over the map of fields `ℚ(q) → Frac k⟦h⟧` with `q ↦ e^h`:
  `φ (c x) = c(e^h) φ x`;
* `φ K_i = 1 ⊗ e^{h d_i H_i}` for all `i`;
* `φ` is a homomorphism of Hopf algebras: the counit of `U_h(𝔤)`, the algebra map to `k⟦h⟧`
  that is `0` at `E_i`, `F_i`, `H_i`, takes `φ x` to `(ε x)(e^h)`; if `Δ x = ∑ y_j ⊗ z_j` then
  the coproduct of `U_h(𝔤)`, into the completed tensor square, takes `φ x` to
  `∑ φ y_j ⊗̂ φ z_j`; the antipode of `U_h(𝔤)` takes `φ x` to `φ (S x)`.  Here `ε`, `Δ` are
  the counit and the coproduct of `Uq.bialgebraCop`, with `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` as in
  `U_h(𝔤)`, and `S` is their antipode `Uq.antipodeCop`;
* `φ` sends Lusztig's form, the subalgebra over `ℤ[q, q⁻¹]` generated by the divided powers of
  `E_i`, `F_i` and the `K_μ`, into `1 ⊗ U_h(𝔤)`.

The maps of `U_h(𝔤)` are extended linearly over `Frac k⟦h⟧`.

See more: lyubashenko-invariants-mcg p.23
Convention: a property of maps, since the source does not fix the images of `E_i`, `F_i`; `U_q(𝔤)` has the Hopf structure `Uq.bialgebraCop`, `Uq.antipodeCop`, with the coproduct of `U_h(𝔤)`; `Frac k⟦h⟧` is the field of Laurent series; any Cartan datum and field `k ⊇ ℚ` replace simple `𝔤`, `ℂ`. -/
structure IsHadicEmbedding
    (φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1) : Prop where
  /-- The homomorphism is injective. -/
  injective : Function.Injective φ
  /-- The homomorphism is semilinear over `q ↦ e^h`. -/
  map_smul : ∀ (c : RatFunc ℚ)
      (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)),
    φ (c • x) = IsHadicEmbedding.fieldHom k c • φ x
  /-- The generator `K_i` goes to `1 ⊗ e^{h d_i H_i}`. -/
  map_K : ∀ i : I,
    φ (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (UhB.K k C 1 i : UhB k C 1)
  /-- The homomorphism respects the counits. -/
  counit : ∀ x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C),
    Hadic.fracMap k
        (UhB.lift k C 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (UhB.counit_relations k C 1))
        (φ x) =
      IsHadicEmbedding.fieldHom k
        ((bialgebraCop (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).counit x)
          ⊗ₜ[k⟦X⟧] (1 : k⟦X⟧)
  /-- The homomorphism respects the coproducts. -/
  comul : ∀ (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) (n : ℕ)
      (y z : Fin n → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)),
    (bialgebraCop (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).comul x =
        ∑ j, y j ⊗ₜ[RatFunc ℚ] z j →
      Hadic.fracMap k (UhB.comul k C 1) (φ x) =
        ∑ j, Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1)) (φ (y j)) *
          Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1)) (φ (z j))
  /-- The homomorphism respects the antipodes. -/
  antipode : ∀ x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C),
    (UhB.antipode k C 1).baseChange (FractionRing k⟦X⟧) (φ x) =
      φ (antipodeCop (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) x)
  /-- Lusztig's form goes into `1 ⊗ U_h(𝔤)`. -/
  lusztig : ∀ x ∈ lusztigForm ℤ ℚ (RootDatum.rootLattice C),
    ∃ u : UhB k C 1, φ x = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] u

end Uq

end QuantumGroup

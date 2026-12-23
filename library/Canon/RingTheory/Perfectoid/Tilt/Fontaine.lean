import Canon.RingTheory.Perfectoid.Tilt.Units
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

universe u v w

open PowerSeries

namespace Perfection

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O]

/-- The coordinate `x ↦ x⁽ⁿ⁾ ∈ O` of `x ∈ R(O/𝔞)`, for `O` separated and complete for the
`𝔞`-adic topology with `O/𝔞` of characteristic `p`: `x⁽ⁿ⁾ = lim_m x̂_{n+m}^{p^m}` for lifts
`x̂_i ∈ O` of `x_i`, i.e. the `n`-th term of the preimage of `x` under Mathlib's bijection
`lim_{x ↦ xᵖ} O ≃* R(O/𝔞)`. The ring structure of `R(O/𝔞)` read through `x ↦ (x⁽ⁿ⁾)_n` is the
transported one: `(xy)⁽ⁿ⁾ = x⁽ⁿ⁾y⁽ⁿ⁾`, `(x + y)⁽ⁿ⁾ = lim_m (x⁽ⁿ⁺ᵐ⁾ + y⁽ⁿ⁺ᵐ⁾)^{pᵐ}`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 52-53, prose, following
Proposition 4.3.1 and Remark 4.3.2.
Catalogue: nt-not-the-notation-x-n-and-the-transported-ring-structure-on-lim-f. -/
noncomputable def untiltCoeff (I : Ideal O) [CharP (O ⧸ I) p] [IsAdicComplete I O] (n : ℕ) :
    Perfection (O ⧸ I) p →* O :=
  (coeffMonoidHom O p n).comp (quotientMulEquiv p I).symm.toMonoidHom

end Perfection

namespace PreTilt

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] [Fact (¬IsUnit (p : O))]
  {k : Type v} [Field k] [CharP k p] [PerfectRing k p]

/-- The embedding `k → R` of the perfect residue field: functoriality of `R(−)` applied to
`j : k → O_{C_K}/(p)`, with `R(k) = k`; concretely `c ↦ (j(c), j(c^{1/p}), j(c^{1/p²}), …)`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, equations (4.2.2)-(4.2.3),
p. 51.
Catalogue: nt-con-embedding-of-the-residue-field-k-into-r. -/
noncomputable def residueFieldEmbedding (j : k →+* ModP O p) : k →+* PreTilt O p :=
  Perfection.lift p k (ModP O p) j

/-- `ε ∈ R` is a compatible system of primitive `p`-power roots of unity: `ε⁽⁰⁾ = 1` and `ε⁽¹⁾`
is a primitive `p`-th root of unity, so that every `ε⁽ⁿ⁾ ∈ O_{C_K}` is a primitive `pⁿ`-th root
of unity. The source's `ε` is a choice of such an element; any two differ by a `ℤ_p^×`-power.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Example 4.3.4, p. 54.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, p. 4, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.2.2, p. 73, prose.
Catalogue: nt-def-the-element-r. -/
def IsCompatibleRootsOfUnity [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) :
    Prop :=
  untiltCoeff p 0 ε = 1 ∧ IsPrimitiveRoot (untiltCoeff p 1 ε) p

/-- Evaluation `F ↦ F(x)` of power series over a ring `A` mapping to `R` by `ι`, at an `x ∈ R`
whose coordinate `x_0` is nilpotent (so every `x_n` is, as `x_nᵖⁿ = x_0`): the `n`-th
coordinate of `F(x)` is the finite sum `Σ_m θ_n(ι(a_m)) x_nᵐ` in `O_{C_K}/(p)`. For `ι` the
embedding of `k` and `x = ε − 1` this is the map `k⟦u⟧ → R` of the source.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 55, prose, between
Theorem 4.3.5 and Lemma 4.3.6.
Catalogue: nt-con-the-local-k-algebra-map-k-u-r-sending-u-to-1. -/
noncomputable def powerSeriesEval {A : Type w} [CommRing A] (ι : A →+* PreTilt O p)
    (x : PreTilt O p) (hx : IsNilpotent (coeff 0 x)) : A⟦X⟧ →+* PreTilt O p :=
  letI : UniformSpace A := ⊥
  letI : UniformSpace (ModP O p) := ⊥
  have ha (n : ℕ) : HasEval (coeff n x) := IsNilpotent.isTopologicallyNilpotent <|
    IsNilpotent.of_pow (m := p ^ n) <| (Perfection.coeffMonoidHom_pow_p_pow_self x n).symm ▸ hx
  let f (n : ℕ) : A⟦X⟧ →+* ModP O p :=
    eval₂Hom (φ := (coeff n).comp ι) continuous_of_discreteTopology (ha n)
  { toFun := fun F => (⟨fun n => f n F, fun n => by
      have h := congrFun (comp_eval₂ (φ := (coeff (n + 1)).comp ι) continuous_of_discreteTopology
        (ha (n + 1)) (ε := frobenius (ModP O p) p) continuous_of_discreteTopology) F
      have hφ : (frobenius (ModP O p) p).comp ((coeff (n + 1)).comp ι) = (coeff n).comp ι :=
        RingHom.ext fun a => coeff_pow_p (ι a) n
      simp only [Function.comp_apply, frobenius_def, hφ, coeff_pow_p] at h
      simpa only [f, coe_eval₂Hom] using h⟩ : Perfection (ModP O p) p)
    map_one' := Perfection.ext fun n => map_one (f n)
    map_mul' := fun F G => Perfection.ext fun n => map_mul (f n) F G
    map_zero' := Perfection.ext fun n => map_zero (f n)
    map_add' := fun F G => Perfection.ext fun n => map_add (f n) F G }

variable [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- The local `k`-algebra map `k⟦u⟧ → R`, `u ↦ ε − 1`, for a compatible system `ε` of primitive
`p`-power roots of unity (`ε − 1 ∈ m_R`; its coordinate `(ε − 1)_0 = ε⁽⁰⁾ − 1` vanishes); `R` is
a `k`-algebra by `residueFieldEmbedding j`. The map depends on the choice of `ε`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 55, prose, between
Theorem 4.3.5 and Lemma 4.3.6.
Catalogue: nt-con-the-local-k-algebra-map-k-u-r-sending-u-to-1. -/
noncomputable def epsilonPowerSeriesHom (j : k →+* ModP O p) (ε : PreTilt O p)
    (hε : IsCompatibleRootsOfUnity p ε) : k⟦X⟧ →+* PreTilt O p :=
  powerSeriesEval p (residueFieldEmbedding p j) (ε - 1) ⟨1, by
    have h0 : Perfection.coeff (ModP O p) p 0 ε = Ideal.Quotient.mk _ (untiltCoeff p 0 ε) :=
      (congrArg (Perfection.coeff (ModP O p) p 0)
        (MulEquiv.apply_symm_apply (Perfection.quotientMulEquiv p (Ideal.span {(p : O)})) ε)).symm
    rw [map_sub, map_one, coeff_def, h0, hε.1, map_one, sub_self, pow_one]⟩

variable [IsDomain (PreTilt O p)]

/-- The canonical subfield `E ⊆ Frac(R)`: the fraction field of the image of `k⟦u⟧ → R`,
`u ↦ ε − 1` (independent of `ε` by Lemma 4.3.6), i.e. the subfield it generates.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 55, prose, following
Lemma 4.3.6.
Catalogue: nt-def-the-canonical-subfield-e-frac-r. -/
noncomputable def normField (j : k →+* ModP O p) (ε : PreTilt O p)
    (hε : IsCompatibleRootsOfUnity p ε) : Subfield (FractionRing (PreTilt O p)) :=
  Subfield.closure (Set.range fun F => algebraMap (PreTilt O p) (FractionRing (PreTilt O p))
    (epsilonPowerSeriesHom p j ε hε F))

/-- The separable closure `E_s` of `E` inside `Frac(R)`: the elements of `Frac(R)` separable over
`E`. As `Frac(R)` is algebraically closed (Theorem 4.3.5), it is a separable closure of `E`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 55-56, prose.
Catalogue: nt-def-the-separable-closure-e-s-of-e-within-frac-r. -/
noncomputable def normFieldSepClosure (j : k →+* ModP O p) (ε : PreTilt O p)
    (hε : IsCompatibleRootsOfUnity p ε) :
    IntermediateField (normField p j ε hε) (FractionRing (PreTilt O p)) :=
  separableClosure (normField p j ε hε) (FractionRing (PreTilt O p))

variable {G : Type w} [Group G] [MulSemiringAction G (FractionRing (PreTilt O p))]

/-- The homomorphism `G_{K∞} → G_E = Aut(E_s/E)`, restriction to `E_s`: `G_{K∞}` is the isotropy
group of `E` in `G = G_K` acting on `Frac(R)` (p. 56, prose), so it acts on `Frac(R)` by
`E`-automorphisms, which preserve the separable closure `E_s` of `E` (`normFieldSepClosure`,
by definition `separableClosure E Frac(R)`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 56, prose.
Catalogue: nt-con-the-homomorphism-g-k-g-e. -/
noncomputable def normFieldGalRestrict (j : k →+* ModP O p) (ε : PreTilt O p)
    (hε : IsCompatibleRootsOfUnity p ε) :
    fixingSubgroup G (normField p j ε hε : Set (FractionRing (PreTilt O p))) →*
      (separableClosure (normField p j ε hε) (FractionRing (PreTilt O p)) ≃ₐ[normField p j ε hε]
        separableClosure (normField p j ε hε) (FractionRing (PreTilt O p))) where
  toFun g := separableClosure.algEquivOfAlgEquiv
    { MulSemiringAction.toRingEquiv G _ (g : G) with
      commutes' := fun e => (mem_fixingSubgroup_iff G).1 g.2 e e.2 }
  map_one' := AlgEquiv.ext fun x => Subtype.ext (one_smul G (x : FractionRing (PreTilt O p)))
  map_mul' g h := AlgEquiv.ext fun x => Subtype.ext
    (mul_smul (g : G) (h : G) (x : FractionRing (PreTilt O p)))

end PreTilt

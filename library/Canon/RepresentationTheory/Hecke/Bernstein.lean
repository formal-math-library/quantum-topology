import Canon.GroupTheory.Coxeter.AffineBraid
import Canon.GroupTheory.Coxeter.Graph
import Canon.GroupTheory.Coxeter.Parabolic
import Canon.RepresentationTheory.Hecke.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.RingQuot
import Mathlib.GroupTheory.SemidirectProduct

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The standard basis element `h_w = h_{s_1} ⋯ h_{s_q}` of `H(W, S)` for a chosen reduced
expression `w = s_1 ⋯ s_q`, as a unit of `H(W, S)` (Lusztig's `q^{-ℓ(w)/2} T_w`); `h_1 = 1`. That it
does not depend on the reduced expression is a result.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (attributed to J. Bernstein), p. 216.
Catalogue: rt-con-standard-basis-iwahori-hecke-algebra. -/
def heckeStandardUnit (w : W) : cs.heckeAlgebraˣ :=
  ((Classical.choose (cs.exists_isReduced w)).map cs.heckeUnit).prod

/-- The anti-spherical projector `ξ = Σ_{w ∈ W_f} (−1)^{ℓ(w)} t_w` with `t_w = v^{ℓ(w)} h_w`, i.e.
`ξ = Σ_{w ∈ W_J} (−v)^{ℓ(w)} h_w` for the finite Weyl group `W_f = W_J` (`J` the finite simple
reflections): the q-analogue of the Schur antisymmetriser, `h_s ξ = −v ξ` for `s ∈ J`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §1.4,
unnumbered, p. 7.
Catalogue: rt-def-anti-spherical-projector. -/
def antisphericalProjector (J : Set B) : cs.heckeAlgebra :=
  ∑ᶠ w ∈ (cs.parabolicSubgroup J : Set W),
    ((-T 1 : ℤ[T;T⁻¹]) ^ cs.length w) • (cs.heckeStandardUnit w : cs.heckeAlgebra)

section Extended

variable {Ω : Type*} [Group Ω] (φ : Ω →* cs.diagramAutGroup)

/-- The extended group `W̃ = W ⋊ Ω` of the Coxeter system `(W, S)`, for a group `Ω` that acts on `W`
by automorphisms permuting `S`. For an affine Weyl group `W` and the elements `Ω` of length `0` it
is the extended affine Weyl group `W_f ⋉ P`, which has a translation `p_λ` for every weight `λ ∈ P`
and is not a Coxeter group in general.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§2, unnumbered, p. 209.
Catalogue: rt-con-bernstein-s-commutative-subalgebra-iwahori-hecke-algebra. -/
abbrev ExtendedGroup : Type _ := W ⋊[cs.diagramAutGroup.subtype.comp φ] Ω

/-- The length function of `W̃ = W ⋊ Ω`, `ℓ(w ω) = ℓ(w)` for `w ∈ W` and `ω ∈ Ω`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§2, unnumbered, p. 209.
Catalogue: rt-con-bernstein-s-commutative-subalgebra-iwahori-hecke-algebra. -/
def extendedLength (x : cs.ExtendedGroup φ) : ℕ := cs.length x.left

/-- The quadratic relations `(h_s + v)(h_s - v⁻¹) = 0`, `s ∈ S`, in the group algebra of the braid
group of `W̃`, whose generators `h_x`, `x ∈ W̃`, satisfy `h_x h_y = h_{xy}` when
`ℓ(xy) = ℓ(x) + ℓ(y)`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§4, unnumbered, pp. 210–211.
Catalogue: rt-con-bernstein-s-commutative-subalgebra-iwahori-hecke-algebra. -/
inductive ExtendedHeckeRel :
    MonoidAlgebra ℤ[T;T⁻¹] (LengthBraidGroup (cs.ExtendedGroup φ) (cs.extendedLength φ)) →
    MonoidAlgebra ℤ[T;T⁻¹] (LengthBraidGroup (cs.ExtendedGroup φ) (cs.extendedLength φ)) → Prop
  | /-- `(h_s + v)(h_s - v⁻¹) = 0`. -/ quadratic (i : B) : ExtendedHeckeRel
      ((MonoidAlgebra.of _ _ (.of (.inl (cs.simple i))) + algebraMap ℤ[T;T⁻¹] _ (T 1)) *
        (MonoidAlgebra.of _ _ (.of (.inl (cs.simple i))) - algebraMap ℤ[T;T⁻¹] _ (T (-1)))) 0

/-- The Hecke algebra `H̃` over `ℤ[v, v⁻¹]`, with `q^{1/2} = v⁻¹`, of the extended group
`W̃ = W ⋊ Ω`: it is given by the invertible generators `h_x = q^{-ℓ(x)/2} T_x`, `x ∈ W̃`, and the
rules `T_x T_y = T_{xy}` when `ℓ(xy) = ℓ(x) + ℓ(y)`, and `(T_s + 1)(T_s - q) = 0` for `s ∈ S`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§4, unnumbered, pp. 210–211.
Catalogue: rt-con-bernstein-s-commutative-subalgebra-iwahori-hecke-algebra. -/
def ExtendedHeckeAlgebra : Type _ := RingQuot (cs.ExtendedHeckeRel φ)

instance : Ring (cs.ExtendedHeckeAlgebra φ) :=
  inferInstanceAs (Ring (RingQuot (cs.ExtendedHeckeRel φ)))

instance : Algebra ℤ[T;T⁻¹] (cs.ExtendedHeckeAlgebra φ) :=
  inferInstanceAs (Algebra ℤ[T;T⁻¹] (RingQuot (cs.ExtendedHeckeRel φ)))

/-- The quotient map from the group algebra of the braid group of `W̃` to `H̃`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§4, unnumbered, pp. 210–211.
Catalogue: rt-con-bernstein-s-commutative-subalgebra-iwahori-hecke-algebra. -/
def ExtendedHeckeAlgebra.mk :
    MonoidAlgebra ℤ[T;T⁻¹] (LengthBraidGroup (cs.ExtendedGroup φ) (cs.extendedLength φ))
      →ₐ[ℤ[T;T⁻¹]] cs.ExtendedHeckeAlgebra φ :=
  RingQuot.mkAlgHom ℤ[T;T⁻¹] (cs.ExtendedHeckeRel φ)

/-- The standard generator `h_x = q^{-ℓ(x)/2} T_x`, `x ∈ W̃`, as a unit of `H̃`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (attributed to J. Bernstein), p. 216.
Catalogue: rt-con-bernstein-s-commutative-subalgebra-iwahori-hecke-algebra. -/
def extendedHeckeUnit (x : cs.ExtendedGroup φ) : (cs.ExtendedHeckeAlgebra φ)ˣ :=
  ((ExtendedHeckeAlgebra.mk cs φ).toMonoidHom.comp (MonoidAlgebra.of ℤ[T;T⁻¹] _)).toHomUnits (.of x)

variable {Λ : Type*} [AddCommGroup Λ] (t : Multiplicative Λ →* cs.ExtendedGroup φ)
  (D : AddSubmonoid Λ)

open Classical in
/-- Bernstein's element `θ_λ` (Lusztig's `K_λ`) for translations `p_λ = t λ` and a dominant cone
`D`: `θ_λ = h_{p_{λ₁}} h_{p_{λ₂}}⁻¹ = q^{-ℓ(p_{λ₁})/2} T_{p_{λ₁}} (q^{-ℓ(p_{λ₂})/2} T_{p_{λ₂}})⁻¹`
for a chosen decomposition `λ = λ₁ − λ₂` with `λ₁, λ₂ ∈ D`, and `1` if there is none. It lies in the
Hecke algebra of the extended group `W̃`, which contains the translations by all the weights.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (attributed to J. Bernstein), p. 216.
Catalogue: rt-con-bernstein-s-commutative-subalgebra-iwahori-hecke-algebra. -/
def bernsteinElement (l : Λ) : (cs.ExtendedHeckeAlgebra φ)ˣ :=
  if h : ∃ p : Λ × Λ, p.1 ∈ D ∧ p.2 ∈ D ∧ l = p.1 - p.2 then
    cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd h.choose.1)) *
      (cs.extendedHeckeUnit φ (t (Multiplicative.ofAdd h.choose.2)))⁻¹
  else 1

/-- Bernstein's commutative subalgebra `A ⊆ H̃`: the `ℤ[v, v⁻¹]`-subalgebra generated by the
elements `θ_λ`, `λ ∈ Λ` (a q-analogue of `ℤ[P] ⊆ ℤ[W̃]`; Bezrukavnikov's span of the `θ_λ`).
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (attributed to J. Bernstein), p. 216.
Catalogue: rt-con-bernstein-s-commutative-subalgebra-iwahori-hecke-algebra. -/
def bernsteinSubalgebra : Subalgebra ℤ[T;T⁻¹] (cs.ExtendedHeckeAlgebra φ) :=
  Algebra.adjoin ℤ[T;T⁻¹]
    (Set.range fun l ↦ (cs.bernsteinElement φ t D l : cs.ExtendedHeckeAlgebra φ))

/-- Lusztig's element `J̃_λ = q^{-ν/2} ε' θ_λ ε` of `H̃`, for `W_J` the finite Weyl group (finite,
`hJ`) with longest element `w₀`, `ν = ℓ(w₀)`, `ε = Σ_{w ∈ W_J} T_w = Σ v^{-ℓ(w)} h_w` and
`ε' = Σ_{w ∈ W_J} (−q)^{ℓ(w)} T_w⁻¹ = Σ (−v⁻¹)^{ℓ(w)} h_w⁻¹` (`q^{1/2} = v⁻¹`, so `q^{-ν/2} = v^ν`).
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose immediately before Lemma 7.3), p. 217.
Catalogue: rt-def-element-j-hecke-algebra. -/
def heckeAlternant (J : Set B) (hJ : Finite (cs.parabolicSubgroup J)) (l : Λ) :
    cs.ExtendedHeckeAlgebra φ :=
  (T (cs.length (cs.parabolicLongestElement J hJ) : ℤ) : ℤ[T;T⁻¹]) •
    ((∑ᶠ w ∈ (cs.parabolicSubgroup J : Set W), ((-T (-1) : ℤ[T;T⁻¹]) ^ cs.length w) •
        (((cs.extendedHeckeUnit φ (.inl w))⁻¹ : (cs.ExtendedHeckeAlgebra φ)ˣ) :
          cs.ExtendedHeckeAlgebra φ)) *
      (cs.bernsteinElement φ t D l : cs.ExtendedHeckeAlgebra φ) *
      ∑ᶠ w ∈ (cs.parabolicSubgroup J : Set W), (T (-(cs.length w : ℤ)) : ℤ[T;T⁻¹]) •
        (cs.extendedHeckeUnit φ (.inl w) : cs.ExtendedHeckeAlgebra φ))

end Extended

end CoxeterSystem

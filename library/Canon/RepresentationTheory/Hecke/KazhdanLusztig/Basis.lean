import Canon.RepresentationTheory.Hecke.Iwahori
import Canon.RepresentationTheory.Hecke.KazhdanLusztig
import Canon.GroupTheory.Coxeter.Bruhat
import Canon.GroupTheory.Coxeter.AffineWeyl

noncomputable section

open LaurentPolynomial

/-- Lusztig's parameters `a_s = v_s − v_s⁻¹`, `b_s = 1` (`v_s = v^{L(s)}`): the relation
`(T_s − v_s)(T_s + v_s⁻¹) = 0` of the Hecke algebra of the weighted Coxeter group `(W, L)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §3.5 (p. 24).
Catalogue: rt-def-involution-h. -/
def CoxeterMatrix.HeckeParameters.lusztig {B : Type*} {M : CoxeterMatrix B} (L : B → ℤ)
    (hL : ∀ i j, Odd (M i j) → L i = L j) : M.HeckeParameters ℤ[T;T⁻¹] :=
  ⟨fun i ↦ T (L i) - T (-L i), fun _ ↦ 1, fun i j h ↦ ⟨by rw [hL i j h], rfl⟩⟩

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The bar involution `h ↦ h̄` of `H`: `Σ a_w T_w ↦ Σ ā_w T̄_w` with `ā` Mathlib's `invert`
(`v ↦ v⁻¹`) and `T̄_w = T_{w⁻¹}⁻¹ = T_{s_1}⁻¹ ⋯ T_{s_q}⁻¹` for the chosen reduced word of `w`,
`T_s⁻¹ = b_s⁻¹ (T_s − a_s)`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §3.1, prose after eq. 3 (p. 13).
See more: Elias–Williamson, *Soergel calculus*, §2.2, unnumbered (p. 14).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.1, unnumbered (p. 5).
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln*, Definition 1.12 (p. 4).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.2, unnumbered (p. 15).
See more: de Cataldo–Migliorini, *The decomposition theorem …*, §4.4, unnumbered (p. 68).
See more: Lusztig, *Singularities, character formulas, and a q-analog*, §4, unnumbered (p. 211).
Catalogue: rt-con-kazhdan-lusztig-bar-involution. -/
def heckeBar (p : M.HeckeParameters ℤ[T;T⁻¹]) (h : cs.iwahoriHeckeAlgebra p) :
    cs.iwahoriHeckeAlgebra p :=
  Finsupp.linearCombination ℤ[T;T⁻¹] (fun w ↦ ((Classical.choose (cs.exists_isReduced w)).map
      fun i ↦ Ring.inverse (p.b i) • (cs.iwahoriHeckeGenerator p i - p.a i • 1)).prod)
    (Finsupp.mapRange (invert (R := ℤ)) (map_zero _)
      ((h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)))

variable (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- Lusztig's involution `†` of `H`: the `A`-linear map with
`T_w† = (−T_{s_1}⁻¹) ⋯ (−T_{s_q}⁻¹) = sgn(w) T_{w⁻¹}⁻¹` for the chosen reduced word of `w`,
`T_s⁻¹ = T_s − (v_s − v_s⁻¹)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §3.5 (p. 24).
Catalogue: rt-def-involution-h. -/
def heckeDagger : cs.iwahoriHeckeAlgebra (.lusztig L hL) →ₗ[ℤ[T;T⁻¹]]
    cs.iwahoriHeckeAlgebra (.lusztig L hL) :=
  Finsupp.linearCombination ℤ[T;T⁻¹] (fun w ↦ ((Classical.choose (cs.exists_isReduced w)).map
      fun i ↦ -(cs.iwahoriHeckeGenerator (.lusztig L hL) i -
        (CoxeterMatrix.HeckeParameters.lusztig L hL).a i • 1)).prod) ∘ₗ
    LinearMap.applyₗ (Finsupp.single 1 1) ∘ₗ
      (cs.iwahoriHeckeAlgebra (.lusztig L hL)).val.toLinearMap

/-- Lusztig's antiautomorphism `♭` of `H`: the `R`-linear map `T_w ↦ T_{w⁻¹}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §3.4 (p. 24).
Catalogue: rt-def-antiautomorphism-h. -/
def heckeFlat {R : Type*} [CommRing R] (p : M.HeckeParameters R) :
    cs.iwahoriHeckeAlgebra p →ₗ[R] cs.iwahoriHeckeAlgebra p :=
  Finsupp.linearCombination R (fun w ↦ cs.iwahoriHeckeStandard p w⁻¹) ∘ₗ
    LinearMap.applyₗ (Finsupp.single 1 1) ∘ₗ (cs.iwahoriHeckeAlgebra p).val.toLinearMap

/-- Soergel's parameters `a_s = v⁻² − 1`, `b_s = v⁻²`: the relation
`T_s² = v⁻² T_e + (v⁻² − 1) T_s` of his Hecke algebra, with `v = T 1` Soergel's own `v`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln*, Notation 1.4 (p. 2). -/
def _root_.CoxeterMatrix.HeckeParameters.soergel (M : CoxeterMatrix B) :
    M.HeckeParameters ℤ[T;T⁻¹] :=
  ⟨fun _ ↦ T (-2) - 1, fun _ ↦ T (-2), fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Auxiliary (a helper, not a printed notion): `v^{ℓ(w)} T_w` for any parameters `p`. It is
Soergel's `T̃_w` only at `p = HeckeParameters.soergel M` (`iwahoriHeckeNormalisedStandard`); at
the generic parameters `T_s² = (v² − 1) T_s + v²` it satisfies `(v T_s)² = v⁴ + (v³ − v) v T_s`. -/
def iwahoriHeckeLengthScaled (p : M.HeckeParameters ℤ[T;T⁻¹]) (w : W) :
    cs.iwahoriHeckeAlgebra p :=
  (T (cs.length w) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard p w

/-- The normalised standard basis element `T̃_w = v^{ℓ(w)} T_w` of Soergel's Hecke algebra, i.e.
at his parameters `HeckeParameters.soergel M` (`T_s² = v⁻² T_e + (v⁻² − 1) T_s`, Notation 1.4),
so that `T̃_s² = 1 + (v⁻¹ − v) T̃_s`; at other parameters the same formula is
`iwahoriHeckeLengthScaled`. Here `v = T 1` is Soergel's own `v`; the `v` of `klBasis`
(Lusztig's normalisation) is Soergel's `v⁻¹`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln*, Definition 1.12 (p. 4).
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln*, Notation 5.6 (p. 13).
Catalogue: rt-not-normalised-kazhdan-lusztig-standard-hecke-basis-element-t-w. -/
def iwahoriHeckeNormalisedStandard (w : W) : cs.iwahoriHeckeAlgebra (.soergel M) :=
  cs.iwahoriHeckeLengthScaled (.soergel M) w

/-- The Kazhdan–Lusztig basis element `c_w = Σ_{x ≤ w} p_{x,w} T_x` of `H` (Lusztig's
normalisation; `C'_w` for `L = ℓ`, `T_s = v⁻¹ T_s^{cl}`, `q = v²`). It is not the `C_w` that
de Cataldo–Migliorini print (`C_s = q^{-1/2}(T_s − q T_e)`): for `L = ℓ` theirs is, by their
(33), `heckeNegInv (c_w)` (proved here at `w = 1` and `w = s` only), the image of `c_w` under the
ring change `v ↦ −v⁻¹` of the coordinates, which fixes `T_x` (not
`T̃_x = iwahoriHeckeLengthScaled _ x`); so
`c_s = T_s + v⁻¹ ↦ T_s − v = q^{-1/2}(T_s^{cl} − q)`.
Not proved here: that dictionary for every `w` (their (33)), nor `c̄_w = c_w`; both are proved here at
`w = 1` and `w = s` only.
See more: de Cataldo–Migliorini, *The decomposition theorem …*, Theorem 4.4.4 (p. 68).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.1, unnumbered (p. 5).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.2, unnumbered (p. 15).
See more: Elias–Williamson, *Soergel calculus*, §1.2, unnumbered (p. 2).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §3.1, prose after Thm 3.2 (p. 13).
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln*, Definition 1.12 (p. 4).
See more: Lusztig, *Singularities, character formulas, and a q-analog*, §4, unnumbered (p. 211).
Catalogue: rt-def-kazhdan-lusztig-basis. -/
def klBasis (w : W) : cs.iwahoriHeckeAlgebra (.lusztig L hL) :=
  ∑ᶠ x ∈ {x | cs.BruhatLE x w},
    cs.klPolynomial L hL x w • cs.iwahoriHeckeStandard (.lusztig L hL) x

/-- The ring change `v ↦ −v⁻¹` of the coordinates of `H` (ours): `Σ a_w T_w ↦ Σ φ(a_w) T_w` with
`φ : A → A` the ring map `v ↦ −v⁻¹` (any parameters over `A`). It fixes `T_w`, not
`T̃_w = v^{ℓ(w)} T_w = iwahoriHeckeLengthScaled p w`. For `L = ℓ` it is the dictionary to
de Cataldo–Migliorini's `C_w`
(`T_s = v⁻¹ T_s^{cl}`, `q = v²`): `c_s = T_s + v⁻¹ ↦ T_s − v = q^{-1/2}(T_s^{cl} − q T_e) = C_s`.
Not claimed: that it is a ring map of `H` (the parameters `v − v⁻¹`, `1` of `L = ℓ` are
`φ`-fixed), nor that it carries `c_w` to `C_w` for every `w` (their (33)).
See more: de Cataldo–Migliorini, *The decomposition theorem …*, Remark 4.4.5 (p. 68) (auxiliary; the
printed notion is `C_w`, reached from `klBasis`).
Catalogue: rt-def-kazhdan-lusztig-basis. -/
def heckeNegInv (p : M.HeckeParameters ℤ[T;T⁻¹]) (h : cs.iwahoriHeckeAlgebra p) :
    cs.iwahoriHeckeAlgebra p :=
  Finsupp.linearCombination ℤ[T;T⁻¹] (cs.iwahoriHeckeStandard p)
    (Finsupp.mapRange (eval₂ (Int.castRingHom ℤ[T;T⁻¹])
      (-(isUnit_T (-1) : IsUnit (T (-1) : ℤ[T;T⁻¹])).unit)) (map_zero _)
      ((h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)))

/-- The coordinate of `h ∈ H` on `c_z`: `Σ_w q'_{z,w} a_w` for `h = Σ_w a_w T_w`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.1 (p. 54).
Catalogue: rt-def-structure-constants-f-f-h. -/
def klBasisCoeff (h : cs.iwahoriHeckeAlgebra (.lusztig L hL)) (z : W) : ℤ[T;T⁻¹] :=
  ((h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)).sum fun w a ↦
    cs.klInversionChainSum L hL z w * a

/-- `f_{x,y,z}`: `T_x T_y = Σ_z f_{x,y,z} T_z`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.1 (p. 54).
Catalogue: rt-def-structure-constants-f-f-h. -/
def klStructureConstF (x y z : W) : ℤ[T;T⁻¹] :=
  ((cs.iwahoriHeckeStandard (.lusztig L hL) x * cs.iwahoriHeckeStandard (.lusztig L hL) y :
    cs.iwahoriHeckeAlgebra (.lusztig L hL)) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
    (Finsupp.single 1 1) z

/-- `f'_{x,y,z}`: `T_x T_y = Σ_z f'_{x,y,z} c_z`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.1 (p. 54).
Catalogue: rt-def-structure-constants-f-f-h. -/
def klStructureConstF' (x y z : W) : ℤ[T;T⁻¹] :=
  cs.klBasisCoeff L hL (cs.iwahoriHeckeStandard _ x * cs.iwahoriHeckeStandard _ y) z

/-- `h_{x,y,z}`: `c_x c_y = Σ_z h_{x,y,z} c_z`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.1 (p. 54).
Catalogue: rt-def-structure-constants-f-f-h. -/
def klStructureConstH (x y z : W) : ℤ[T;T⁻¹] :=
  cs.klBasisCoeff L hL (cs.klBasis L hL x * cs.klBasis L hL y) z

/-- The inverse Kazhdan–Lusztig polynomial `g_{z,x}` (Soergel's normalisation, `L = ℓ`): the
coefficient of `H̲_z` in `H_x = Σ_z g_{z,x} H̲_z`, i.e. `q̄'_{z,x}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, Remark 6.10 (p. 34).
Catalogue: rt-def-inverse-kazhdan-lusztig-polynomial. -/
def inverseKLPolynomial (z x : W) : ℤ[T;T⁻¹] :=
  invert (cs.klInversionChainSum (fun _ ↦ 1) (fun _ _ _ ↦ rfl) z x)

/-- Libedinsky's `b_x ∗ b_y = b_x b_y / (v + v⁻¹)` (`L = ℓ`): an `h` with `(v + v⁻¹) h = b_x b_y`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §3.2.4, prose (p. 17).
Catalogue: rt-not-product-kazhdan-lusztig-basis-elements. -/
def klStar (x y : W) : cs.iwahoriHeckeAlgebra (.lusztig (fun _ ↦ 1) fun _ _ _ ↦ rfl) :=
  Classical.epsilon fun h ↦ (T 1 + T (-1) : ℤ[T;T⁻¹]) • h =
    cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) x * cs.klBasis (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y

/-- `ϕ(C) = ϕ(w_C)` for a right coset `C ∈ W_Θ\W`, `w_C = cs.longestCosetRep Θ C` its longest
element (`C.out` if `C` has none, i.e. `W_Θ` infinite).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §3, p. 126.
Catalogue: rt-not-c-w-w. -/
def extendByLongestCosetRep {X : Type*} (Θ : Set B) (ϕ : W → X)
    (C : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Θ))) : X :=
  ϕ (cs.longestCosetRep Θ C)

end CoxeterSystem

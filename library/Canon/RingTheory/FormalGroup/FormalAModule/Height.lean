import Canon.RingTheory.FormalGroup.Deformation
import Canon.RingTheory.FormalGroup.FormalAModule.Basic
import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Canon.RingTheory.FormalGroup.Height.Field
import Canon.RingTheory.FormalGroup.Logarithm
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Unramified.Basic

noncomputable section

open IsLocalRing

namespace FormalAModule

variable {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]

/-- The `A`-height of a formal `A`-module `M` over a local ring `B`: the largest `h ∈ ℕ ∪ {∞}` with
`[π]_M(X) ≡ 0 mod (𝔪_B, degree q^h)`, i.e. `q^h ≤ ord` of the reduction of `[π]_M(X)`.
See more: Hazewinkel, Formal Groups and Applications, §21.8, Definition (21.8.2).
Catalogue: ht-def-formal-a-module-height-a-height. -/
def aHeight [IsLocalRing A] [IsLocalRing B] (M : FormalAModule A B) (π : A) : ℕ∞ :=
  ⨆ (h : ℕ) (_ : ((Nat.card (ResidueField A) ^ h : ℕ) : ℕ∞) ≤
    (PowerSeries.map (residue B) (M.smul π)).order), (h : ℕ∞)

/-- `f ∈ L[[X]]` is an `A`-logarithm of `M` over the `B`-algebra `L`: a logarithm of the law
(`f(X) ≡ X` modulo degree `2`, `f(F(X, Y)) = f(X) + f(Y)`) with `f([a]_M(X)) = a f(X)`.
See more: Hazewinkel, Formal Groups and Applications, §21.8, (21.8.5).
Catalogue: ht-def-functional-equation-formal-a-module. -/
def IsALogarithm (M : FormalAModule A B) {L : Type*} [CommRing L] [Algebra B L]
    (f : PowerSeries L) : Prop :=
  FormalGroup.IsLogarithm (M.law.toFormalGroup.map (algebraMap B L)) f ∧
    ∀ a, f.subst (PowerSeries.map (algebraMap B L) (M.smul a)) =
      PowerSeries.C (algebraMap B L (algebraMap A B a)) * f

/-- `M` over the local domain `B ⊂ L` is a functional-equation formal `A`-module for the lift `σ`
of `x ↦ x^q` (`σ` fixes `A`, maps `B` to `B`, `σ(b) ≡ b^q mod 𝔪_B`) and `π_L ∈ B`: some
`A`-logarithm `f` has `f(X) - Σ_{i ≥ 1} π_L⁻¹ vᵢ σ^i_* f(X^{q^i}) ∈ B[[X]]` for some `vᵢ ∈ B`.
See more: Hazewinkel, Formal Groups and Applications, §21.8, (21.8.5).
Catalogue: ht-def-functional-equation-formal-a-module. -/
def IsFunctionalEquation [IsLocalRing A] [IsLocalRing B] (M : FormalAModule A B) (L : Type*)
    [Field L] [Algebra B L] (σ : L →+* L) (πL : B) : Prop :=
  (∀ a, σ (algebraMap B L (algebraMap A B a)) = algebraMap B L (algebraMap A B a)) ∧
  (∀ b, ∃ c, σ (algebraMap B L b) = algebraMap B L c ∧
    c - b ^ Nat.card (ResidueField A) ∈ maximalIdeal B) ∧
  ∃ (f : PowerSeries L) (v : ℕ+ → B), M.IsALogarithm f ∧ ∀ n, PowerSeries.coeff n f -
    ∑ i ∈ Finset.range n, (if Nat.card (ResidueField A) ^ (i + 1) ∣ n then
      (algebraMap B L πL)⁻¹ * algebraMap B L (v i.succPNat) *
        (σ ^ (i + 1)) (PowerSeries.coeff (n / Nat.card (ResidueField A) ^ (i + 1)) f) else 0) ∈
    (algebraMap B L).range

variable (A B) in
/-- The additive formal `A`-module `𝔾_a(X, Y) = X + Y`, `[a](X) = aX`, over `B`, the value of the
choices `standard` and `universalATypical` when nothing qualifies.
See more: Hazewinkel, Formal Groups and Applications, §24.5, (24.5.2).
Catalogue: ht-def-standard-formal-a-module-of-a-height-h. -/
def additive : FormalAModule A B :=
  have hs (c : B) {σ : Type} {f : MvPowerSeries σ B} (hf : PowerSeries.HasSubst f) :
      (c • PowerSeries.X : PowerSeries B).subst f = c • f := by
    rw [PowerSeries.subst_smul hf, PowerSeries.subst_X hf]
  { law := ⟨FormalGroup.𝔾ₐ⟩
    smul a := algebraMap A B a • PowerSeries.X
    constantCoeff_smul a := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
        PowerSeries.coeff_zero_X, smul_zero]
    smul_map_add a := by
      have hX : MvPowerSeries.HasSubst fun i : Fin 2 ↦
          algebraMap A B a • (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) :=
        MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ PowerSeries.HasSubst.smul_X _ i
      have hf : (fun i ↦ (algebraMap A B a • PowerSeries.X : PowerSeries B).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) = fun i ↦ algebraMap A B a •
            MvPowerSeries.X i := funext fun i ↦ hs _ (PowerSeries.HasSubst.X i)
      rw [hf, hs _ (PowerSeries.HasSubst.of_constantCoeff_zero
          FormalGroup.𝔾ₐ.zero_constantCoeff), FormalGroup.𝔾ₐ_toPowerSeries,
        MvPowerSeries.subst_add hX, MvPowerSeries.subst_X hX, MvPowerSeries.subst_X hX,
        _root_.smul_add]
    smul_add a b := by
      have hX : MvPowerSeries.HasSubst ![algebraMap A B a • (PowerSeries.X : PowerSeries B),
          algebraMap A B b • PowerSeries.X] :=
        MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
          fin_cases i
          exacts [PowerSeries.HasSubst.smul_X' _, PowerSeries.HasSubst.smul_X' _]
      change _ = (FormalGroup.𝔾ₐ (R := B)).toPowerSeries.subst _
      rw [FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hX, MvPowerSeries.subst_X hX,
        MvPowerSeries.subst_X hX, map_add, add_smul]
      rfl
    smul_mul a b := by rw [hs _ (PowerSeries.HasSubst.smul_X' _), map_mul, mul_smul]
    smul_one := by rw [map_one, one_smul]
    coeff_one_smul a := by
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one] }

/-- Base change `φ_* M` of a formal `A`-module along an `A`-algebra map `φ : B → B'`: `φ` applied
to the coefficients of `F(X, Y)` and of every `[a]_F(X)`; reduction modulo an ideal is a case.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.2) The moduli problem.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
def map {B' : Type*} [CommRing B'] [Algebra A B'] (M : FormalAModule A B) (φ : B →ₐ[A] B') :
    FormalAModule A B' where
  law := (FormalGroup.FGL.baseChange (φ : B →+* B')).obj M.law
  smul a := PowerSeries.map (φ : B →+* B') (M.smul a)
  constantCoeff_smul a := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, M.constantCoeff_smul, map_zero]
  smul_map_add a := by
    change (PowerSeries.map _ _).subst (MvPowerSeries.map _ _) = (MvPowerSeries.map _ _).subst _
    rw [← PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero
      M.law.toFormalGroup.zero_constantCoeff), M.smul_map_add, MvPowerSeries.map_subst
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ PowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.constantCoeff_X i) _ (M.constantCoeff_smul a))]
    congr 1
    funext i
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), MvPowerSeries.map_X]
  smul_add a b := by
    change MvPowerSeries.map _ _ = (MvPowerSeries.map _ _).subst _
    rw [M.smul_add, MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero
      fun i ↦ by fin_cases i; exacts [M.constantCoeff_smul a, M.constantCoeff_smul b])]
    congr 1
    funext i
    fin_cases i <;> rfl
  smul_mul a b := by
    rw [M.smul_mul]
    exact PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero'
      (M.constantCoeff_smul b)) _
  smul_one := by rw [M.smul_one, PowerSeries.map_X]
  coeff_one_smul a := by rw [PowerSeries.coeff_map, M.coeff_one_smul]; exact φ.commutes a

section Standard

variable (A) [IsLocalRing A] (K : Type*) [Field K] [Algebra A K]

/-- The logarithm `f_h^A(X) = X + π⁻¹X^{q^h} + π⁻²X^{q^{2h}} + ⋯` of `F_h^A`, over `K = Frac A`:
the Lubin–Tate logarithm `lubinTateLog π (q^h)`.
See more: Hazewinkel, Formal Groups and Applications, §24.5, (24.5.2).
Catalogue: ht-def-standard-formal-a-module-of-a-height-h. -/
def standardLog [IsDomain A] [IsFractionRing A K] (π : A) (h : ℕ+) : PowerSeries K :=
  FormalGroup.lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A) ^ (h : ℕ))

/-- The standard formal `A`-module `F_h^A(X, Y)` of `A`-height `h` over `A`: the formal `A`-module
with `A`-logarithm `f_h^A` over `K`. It exists by the functional-equation lemma and is unique,
`A → K` being injective; this chooses it.
See more: Hazewinkel, Formal Groups and Applications, §24.5, (24.5.2).
Catalogue: ht-def-standard-formal-a-module-of-a-height-h. -/
def standard [IsDomain A] [IsFractionRing A K] (π : A) (h : ℕ+) : FormalAModule A A :=
  @Classical.epsilon _ ⟨additive A A⟩ fun M ↦ M.IsALogarithm (standardLog A K π h)

/-- The reduction `F̄_h^A(X, Y)` of `F_h^A` modulo `𝔪_A`, a formal `A`-module over `k = A/𝔪_A`.
See more: Hazewinkel, Formal Groups and Applications, §24.5, (24.5.2).
Catalogue: ht-def-standard-formal-a-module-of-a-height-h. -/
def standardReduction [IsDomain A] [IsFractionRing A K] (π : A) (h : ℕ+) :
    FormalAModule A (ResidueField A) :=
  (standard A K π h).map (Algebra.ofId A (ResidueField A))

end Standard

section CharPoly

variable {k' : Type*} [Field k'] [Finite k'] [Algebra A k'] (G : FormalAModule A k') (kc : Type*)
  [Field kc] [Algebra k' kc]

/-- `P(φ)` in `A-End(G)` over `k^c`, for `P = Σ bⱼ xʲ` over a ring acting by `ι` and
`φ = X^{q'}` (`q' = #k'`): the `G`-sum `G(ι(b₀)(X), G(ι(b₁)(X^{q'}), ⋯ G(ι(bₙ)(X^{q'ⁿ}), 0)))`.
See more: Hazewinkel, Formal Groups and Applications, §24.5, (24.5.2).
Catalogue: ht-con-characteristic-a-polynomial-of-a-formal-a-module-over-a-fini. -/
def frobeniusPolyEval {Af : Type*} [CommRing Af] (ι : Af → PowerSeries kc)
    (P : Polynomial Af) : PowerSeries kc :=
  (List.range (P.natDegree + 1)).foldr (fun j acc ↦
    (G.law.toFormalGroup.map (algebraMap k' kc)).toPowerSeries.subst
      ![(ι (P.coeff j)).subst (PowerSeries.X ^ Nat.card k' ^ j : PowerSeries kc), acc]) 0

/-- The characteristic `A`-polynomial `Ψ_G^A(x) = x^e + b₁x^{e-1} + ⋯ + b_e` over `A_f` (`poly`),
with the injective action `ι` of `A_f ≅ Λ_A(G)` on `G` over `k^c` by endomorphisms commuting
with `φ = X^{q'}`, `J(ι b) = j(b)`, and `Ψ` of least degree among monic `P` with `P(φ) = 0`.
`A_f` is pinned to `Λ_A(G)`: a finite formally unramified `A`-domain with `ι(A_f) ⊆ K(φ)`
(`[a]_G ∘ ι(b) = P(φ)`, `P ∈ A[x]`), maximal among such: every endomorphism in `K(φ)` commuting
with `φ` has its linear coefficient `J` in `j(A_f)`, so `A_f` has the residue field of `K(φ)`.
See more: Hazewinkel, Formal Groups and Applications, §24.5, (24.5.2).
Catalogue: ht-con-characteristic-a-polynomial-of-a-formal-a-module-over-a-fini. -/
structure CharAPolynomial [IsAlgClosed kc] (Af : Type*) [CommRing Af] [IsDomain Af] [Algebra A Af]
    [Module.Finite A Af] [Algebra.FormallyUnramified A Af] (j : Af →+* k') where
  /-- The action `b ↦ ι(b)(X) ∈ A-End(G)` of `A_f`, through `λ⁻¹ : A_f ≅ Λ_A(G)`. -/
  ι : Af → PowerSeries kc
  ι_injective : Function.Injective ι
  constantCoeff_ι (b : Af) : (ι b).constantCoeff = 0
  ι_map_add (b : Af) : (ι b).subst (G.law.toFormalGroup.map (algebraMap k' kc)).toPowerSeries =
    (G.law.toFormalGroup.map (algebraMap k' kc)).toPowerSeries.subst
      fun i ↦ (ι b).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) kc)
  ι_add (b c : Af) :
    ι (b + c) = (G.law.toFormalGroup.map (algebraMap k' kc)).toPowerSeries.subst ![ι b, ι c]
  ι_mul (b c : Af) : ι (b * c) = (ι b).subst (ι c)
  ι_algebraMap (a : A) : ι (algebraMap A Af a) = PowerSeries.map (algebraMap k' kc) (G.smul a)
  ι_comm (b : Af) : (ι b).subst (PowerSeries.X ^ Nat.card k' : PowerSeries kc) =
    (PowerSeries.X ^ Nat.card k' : PowerSeries kc).subst (ι b)
  coeff_one_ι (b : Af) : PowerSeries.coeff 1 (ι b) = algebraMap k' kc (j b)
  /-- `ι(A_f) ⊆ K(φ)`: `[a]_G ∘ ι(b) = P(φ)` for some `a` with `[a]_G ≠ 0` and `P ∈ A[x]`. -/
  ι_mem (b : Af) : ∃ a : A, G.smul a ≠ 0 ∧ ∃ P : Polynomial A,
    (PowerSeries.map (algebraMap k' kc) (G.smul a)).subst (ι b) =
      G.frobeniusPolyEval kc (fun c ↦ PowerSeries.map (algebraMap k' kc) (G.smul c)) P
  /-- `A_f` is maximal unramified in `K(φ)`: an endomorphism `x` of `G` over `k^c` commuting with
  `φ` and lying in `K(φ)` has `J(x) ∈ j(A_f)`. -/
  maximal (x : PowerSeries kc) : x.constantCoeff = 0 →
    x.subst (G.law.toFormalGroup.map (algebraMap k' kc)).toPowerSeries =
      (G.law.toFormalGroup.map (algebraMap k' kc)).toPowerSeries.subst
        (fun i ↦ x.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) kc)) →
    x.subst (PowerSeries.X ^ Nat.card k' : PowerSeries kc) =
      (PowerSeries.X ^ Nat.card k' : PowerSeries kc).subst x →
    (∃ a : A, G.smul a ≠ 0 ∧ ∃ P : Polynomial A,
      (PowerSeries.map (algebraMap k' kc) (G.smul a)).subst x =
        G.frobeniusPolyEval kc (fun c ↦ PowerSeries.map (algebraMap k' kc) (G.smul c)) P) →
    ∃ b : Af, PowerSeries.coeff 1 x = algebraMap k' kc (j b)
  /-- The polynomial `Ψ_G^A`. -/
  poly : Polynomial Af
  monic : poly.Monic
  eval_eq_zero : G.frobeniusPolyEval kc ι poly = 0
  natDegree_le (P : Polynomial Af) :
    P.Monic → G.frobeniusPolyEval kc ι P = 0 → poly.natDegree ≤ P.natDegree

end CharPoly

section Lift

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [Algebra A R]

/-- A lift of a formal `A`-module `Φ` over `k_R = R/𝔪_R`: a formal `A`-module `F` over `R` reducing
to `Φ` modulo `𝔪_R`, i.e. `(F, id)` is a deformation of `Φ` and the `[a]_F` reduce to `[a]_Φ`.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.2) The moduli problem.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
structure Lift (Φ : FormalAModule A (ResidueField R)) extends FormalAModule A R where
  reduction : (FormalGroup.FGL.baseChange (RingHom.id _)).obj Φ.law =
    (FormalGroup.FGL.baseChange (residue R)).obj law
  map_smul_residue (a : A) : PowerSeries.map (residue R) (smul a) = Φ.smul a

variable {R} {Φ : FormalAModule A (ResidueField R)}

/-- The deformation `(F, id) ∈ Def_Φ(R)` underlying a lift `F`.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.2) The moduli problem.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
def Lift.toDef (F : Φ.Lift R) : FormalGroup.Def Φ.law R := ⟨F.law, RingHom.id _, F.reduction⟩

/-- A `*`-isomorphism of lifts `α : F → G`: a `⋆`-isomorphism of the deformations (an isomorphism
with `α(X) ≡ X mod 𝔪_R`) that is a formal `A`-module map, `α([a]_F(X)) = [a]_G(α(X))`.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.2) The moduli problem.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
structure Lift.StarIso (F G : Φ.Lift R) extends FormalGroup.Def.StarIso F.toDef G.toDef where
  map_smul (a : A) : (FormalGroup.Iso.hom iso).subst (F.smul a) =
    (G.smul a).subst (FormalGroup.Iso.hom iso)

/-- A `*`-isomorphism is strict if `α(X) ≡ X mod degree 2`, i.e. `α'(0) = 1`.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.2) The moduli problem.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
def Lift.StarIso.IsStrict {F G : Φ.Lift R} (α : F.StarIso G) : Prop :=
  PowerSeries.coeff 1 (FormalGroup.Iso.hom α.iso) = 1

/-- Lifts `F`, `G` are `*`-isomorphic: some `*`-isomorphism `F → G` exists.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.2) The moduli problem.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
def Lift.IsStarIsomorphic (F G : Φ.Lift R) : Prop := Nonempty (F.StarIso G)

/-- Lifts `F`, `G` are strictly `*`-isomorphic: some strict `*`-isomorphism `F → G` exists.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.2) The moduli problem.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
def Lift.IsStrictlyStarIsomorphic (F G : Φ.Lift R) : Prop := ∃ α : F.StarIso G, α.IsStrict

end Lift

section Family

variable (A) [IsLocalRing A] (K : Type*) [Field K] [Algebra A K]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- `f_V^A(X) = X + Σ_{i ≥ 1} π⁻¹ Vᵢ σ^i_* f_V^A(X^{q^i})` over `K[V] = K[V₁, V₂, …]`,
`σ(Vᵢ) = Vᵢ^q`: the logarithm of the universal `A`-typical formal `A`-module.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.3).
Catalogue: ht-con-the-family-of-lifts-f-s-x-y-indexed-by-an-h-tuple-s. -/
def universalATypicalLog [IsDomain A] [Finite (ResidueField A)] [IsFractionRing A K] (π : A) :
    PowerSeries (MvPolynomial ℕ+ K) :=
  PowerSeries.functionalEquationSeries (MvPolynomial.expand (Nat.card (ResidueField A))).toRingHom
    (Nat.card (ResidueField A)) Finite.one_lt_card
    (fun i ↦ MvPolynomial.C (algebraMap A K π)⁻¹ * MvPolynomial.X i) (PowerSeries.X : PowerSeries ℤ)

/-- The universal `A`-typical formal `A`-module `F_V(X, Y)` over `A[V]`, with `A`-logarithm `f_V^A`
(it exists by the functional-equation lemma and is then unique; this chooses it).
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.3).
Catalogue: ht-con-the-family-of-lifts-f-s-x-y-indexed-by-an-h-tuple-s. -/
def universalATypical [IsDomain A] [Finite (ResidueField A)] [IsFractionRing A K] (π : A) :
    FormalAModule A (MvPolynomial ℕ+ A) :=
  @Classical.epsilon _ ⟨additive A _⟩ fun M ↦ M.IsALogarithm (universalATypicalLog A K π)

variable {R : Type*} [CommRing R] [IsLocalRing R] [Algebra A R]

/-- The substitution `Vᵢ ↦ sᵢ` (`i < h`), `V_h ↦ v̄_h + s_h`, `Vᵢ ↦ v̄ᵢ` (`i > h`), for the lifts
`v̄ᵢ ∈ R` of `vᵢ` and an `h`-tuple `s` in `𝔪_R` (`v̄ᵢ` for `i < h` is not used: `vᵢ = 0` there).
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.3).
Catalogue: ht-con-the-family-of-lifts-f-s-x-y-indexed-by-an-h-tuple-s. -/
def liftFamilySubst (h : ℕ+) (v : ℕ+ → R) (s : Fin h → maximalIdeal R) :
    MvPolynomial ℕ+ A →ₐ[A] R :=
  MvPolynomial.aeval fun i ↦ (if (i : ℕ) < h then 0 else v i) +
    if hi : (i : ℕ) ≤ h then (s ⟨i - 1, by have := i.pos; omega⟩ : R) else 0

/-- The lift `F_Φ^(s)(X, Y)` of `Φ = F_v`: the image of `F_V` under `liftFamilySubst`.
See more: Hazewinkel, Formal Groups and Applications, §22.4, (22.4.3).
Catalogue: ht-con-the-family-of-lifts-f-s-x-y-indexed-by-an-h-tuple-s. -/
def liftFamily [IsDomain A] [Finite (ResidueField A)] [IsFractionRing A K] (π : A) (h : ℕ+)
    (v : ℕ+ → R) (s : Fin h → maximalIdeal R) : FormalAModule A R :=
  (universalATypical A K π).map (liftFamilySubst A h v s)

end Family

end FormalAModule

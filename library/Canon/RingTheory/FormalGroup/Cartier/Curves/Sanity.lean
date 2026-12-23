import Canon.RingTheory.FormalGroup.Cartier.Curves
import Canon.RingTheory.FormalGroup.InfiniteDimensional.Sanity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.ZMod.Basic

noncomputable section

open MvPowerSeries InfiniteDimFormalGroup

private theorem subst₂_additiveLaw {I τ : Type*} (a b : I → MvPowerSeries τ ℤ) :
    subst₂ (additiveLaw I).law a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) ℤ) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × I) ℤ) :
        MvPowerSeries (Fin 2 × I) ℤ) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  change subst _ (X (0, i) + X (1, i)) = _
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

private theorem subst₂_affineLaw {τ : Type*} (a b : ℕ → MvPowerSeries τ ℤ) :
    subst₂ affineLaw.law a b = fun i ↦ a i + b i + a 0 * b i := by
  funext i
  have e : (X (0, i) + X (1, i) + X (0, 0) * X (1, i) : MvPowerSeries (Fin 2 × ℕ) ℤ) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) + MvPolynomial.X (0, 0) *
        MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × ℕ) ℤ) : MvPowerSeries (Fin 2 × ℕ) ℤ) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X,
      MvPolynomial.coe_X, MvPolynomial.coe_X]
  change subst _ (X (0, i) + X (1, i) + X (0, 0) * X (1, i)) = _
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem coeff_X_mul_X' {σ : Type*} (d : σ →₀ ℕ) (s t : σ) [DecidableEq σ] :
    coeff d (X s * X t : MvPowerSeries σ ℤ) =
      if d = Finsupp.single s 1 + Finsupp.single t 1 then 1 else 0 := by
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, mul_one]

/-- The one-component curve `t²`. -/
def curveSq : Mor ℤ Unit Unit :=
  ⟨fun _ ↦ X () ^ 2, fun _ ↦ by simp, hasSubst_of_constantCoeff_zero fun _ ↦ by simp⟩

namespace InfiniteDimFormalGroup

/-- Non-instance: the constant family `α_j = X_0`, `j ∈ ℕ`, is not in `Mor(ℕ, ℕ)`: the monomial
`X_0` occurs in infinitely many components.
Catalogue: ht-con-mor-i-j. -/
theorem Mor.not_exists_const_X : ¬ ∃ α : Mor ℤ ℕ ℕ, α.toFun = fun _ ↦ X 0 := by
  classical
  rintro ⟨α, h⟩
  have := α.hasSubst.coeff_zero (Finsupp.single 0 1)
  rw [h] at this
  exact Set.infinite_univ (by simpa [coeff_X] using this)

/-- For a finite index set `J`, every `J`-tuple without constant terms is in `Mor(I, J)` (compact
support is automatic).
Catalogue: ht-con-mor-i-j. -/
theorem Mor.exists_of_finite {A I : Type*} [CommRing A] (f : Fin 2 → MvPowerSeries I A)
    (hf : ∀ j, (f j).constantCoeff = 0) : ∃ α : Mor A I (Fin 2), α.toFun = f :=
  ⟨⟨f, hf, hasSubst_of_constantCoeff_zero hf⟩, rfl⟩

/-- Non-instance: over `ZMod 4` the constant family `α = 2` is not in `Mor(1, 1)`. Its constant
term is nilpotent (so `HasSubst` alone would accept it) but nonzero, and `Mor` requires `α(0) = 0`.
Catalogue: ht-con-mor-i-j. -/
theorem Mor.not_exists_const_two : ¬ ∃ α : Mor (ZMod 4) Unit Unit, α.toFun = fun _ ↦ C 2 := by
  rintro ⟨α, h⟩
  have h0 := α.constantCoeff_eq_zero ()
  rw [h, constantCoeff_C] at h0
  exact absurd h0 (by decide)

/-- The additive law `F(X, Y) = X + Y` with the infinite index set `ℕ`, as an element of
`Mor(ℕ ⊔ ℕ, ℕ)`: `F(X, Y)` itself lies in `Mor(I ⊔ I, I)` (27.1.5); the compact-support condition is
non-vacuous since `J = ℕ` is infinite.
See more: Hazewinkel, Formal Groups and Applications, (27.1.3), (27.1.5). -/
def Mor.additiveLawMor : Mor ℤ (Fin 2 × ℕ) ℕ :=
  (additiveLaw ℕ).lawMor

/-- (27.1.4): `{β | coeff n β_j = coeff n α_j for all j ∈ J}` is open, congruence uniform in `j`.
Catalogue: ht-con-the-compact-open-type-topology-on-mor-i-j. -/
theorem Mor.isOpen_setOf_coeff_eq {A I J : Type*} [CommRing A] (α : Mor A I J) (n : I →₀ ℕ) :
    IsOpen {β : Mor A I J | ∀ j, coeff n (β.toFun j) = coeff n (α.toFun j)} := by
  let : TopologicalSpace (J → A) := ⊥
  have : DiscreteTopology (J → A) := ⟨rfl⟩
  refine TopologicalSpace.le_def.1 (iInf_le (fun n : I →₀ ℕ ↦ TopologicalSpace.induced
    (fun β : Mor A I J ↦ fun j ↦ coeff n (β.toFun j)) ⊥) n) _ ?_
  exact isOpen_induced_iff.2 ⟨{fun j ↦ coeff n (α.toFun j)}, isOpen_discrete _, by
    ext β; simp [funext_iff]⟩

/-- The curves `t^{k+1}` converge to `0` (the topology is not discrete).
Catalogue: ht-con-the-compact-open-type-topology-on-mor-i-j. -/
theorem Mor.tendsto_X_pow_zero : Filter.Tendsto (fun k : ℕ ↦ (⟨fun _ ↦ X () ^ (k + 1),
    fun _ ↦ by simp, hasSubst_of_constantCoeff_zero fun _ ↦ by simp⟩ : Mor ℤ Unit Unit))
    Filter.atTop (nhds 0) := by
  classical
  let : TopologicalSpace (Unit → ℤ) := ⊥
  have : DiscreteTopology (Unit → ℤ) := ⟨rfl⟩
  change Filter.Tendsto _ _ (@nhds _ (⨅ n : Unit →₀ ℕ, TopologicalSpace.induced
    (fun α : Mor ℤ Unit Unit ↦ fun j ↦ coeff n (α.toFun j)) ⊥) 0)
  rw [nhds_iInf]
  refine Filter.tendsto_iInf.2 fun n ↦ ?_
  rw [nhds_induced, nhds_discrete, Filter.tendsto_comap_iff, Filter.tendsto_pure]
  refine Filter.eventually_atTop.2 ⟨n (), fun k hk ↦ funext fun _ ↦ ?_⟩
  simp only [Function.comp_apply, coeff_X_pow]
  rw [if_neg]
  · exact (map_zero (coeff n)).symm
  · intro h
    have := congrArg (fun m ↦ m ()) h
    simp at this
    omega

/-- For the additive law, `F(α, β) = α + β` componentwise.
Catalogue: ht-con-group-structure-on-mor-i-j-induced-by-a-formal-group-law. -/
theorem Mor.add_additiveLaw {I J : Type*} (α β : Mor ℤ I J) :
    (Mor.add (additiveLaw J) α β).toFun = α.toFun + β.toFun :=
  subst₂_additiveLaw α.toFun β.toFun

/-- For the non-commutative law `X_i + Y_i + X_0 Y_i`, `(δ_0 +_F δ_1)_1 = t + t²` (while
`(δ_1 +_F δ_0)_1 = t`): the first argument is substituted for `X`.
Catalogue: ht-con-group-structure-on-mor-i-j-induced-by-a-formal-group-law. -/
theorem Mor.add_affineLaw_standard :
    Mor.toFun (Curve.standard affineLaw 0 + Curve.standard affineLaw 1) 1 = X () + X () ^ 2 := by
  change subst₂ affineLaw.law (Mor.toFun (Curve.standard affineLaw 0))
    (Mor.toFun (Curve.standard affineLaw 1)) 1 = _
  rw [subst₂_affineLaw]
  simp [Curve.standard, sq]

/-- Non-instance: `α(X) = X²` is not an endomorphism of the additive law (`(X + Y)² ≠ X² + Y²`).
Catalogue: ht-def-homomorphism-of-formal-group-laws-2. -/
theorem Hom.not_exists_sq : ¬ ∃ φ : Hom (additiveLaw Unit) (additiveLaw Unit),
    φ.toFun = fun _ ↦ X () ^ 2 := by
  classical
  rintro ⟨φ, hφ⟩
  have h := congrFun (congrArg Mor.toFun φ.map_add) ()
  change (φ.toFun ()).subst (additiveLaw Unit).law = subst₂ (additiveLaw Unit).law
    (fun j ↦ (φ.toFun j).subst (Mor.var 0 : Mor ℤ (Fin 2 × Unit) Unit).toFun)
    (fun j ↦ (φ.toFun j).subst (Mor.var 1 : Mor ℤ (Fin 2 × Unit) Unit).toFun) () at h
  rw [subst₂_additiveLaw, hφ] at h
  simp only [Pi.add_apply] at h
  rw [subst_pow (additiveLaw Unit).hasSubst_law, subst_X (additiveLaw Unit).hasSubst_law,
    subst_pow (Mor.var 0).hasSubst, subst_X (Mor.var 0).hasSubst, subst_pow (Mor.var 1).hasSubst,
    subst_X (Mor.var 1).hasSubst] at h
  change (X (0, ()) + X (1, ()) : MvPowerSeries (Fin 2 × Unit) ℤ) ^ 2 =
    X (0, ()) ^ 2 + X (1, ()) ^ 2 at h
  have h2 : (X (0, ()) * X (1, ()) + X (0, ()) * X (1, ()) : MvPowerSeries (Fin 2 × Unit) ℤ) = 0 :=
    by linear_combination h
  have := congrArg (coeff (Finsupp.single ((0 : Fin 2), ()) 1 + Finsupp.single (1, ()) 1)) h2
  rw [_root_.map_add, coeff_X_mul_X', if_pos rfl, map_zero] at this
  norm_num at this

/-- `δ_i ∈ 𝒞¹(F; A)` and `δ_i ∉ 𝒞²(F; A)` over a nonzero ring.
Catalogue: ht-def-curve-in-a-formal-group-law. -/
theorem Curve.standard_mem_filtration {A I : Type*} [CommRing A] [Nontrivial A] [DecidableEq I]
    (F : InfiniteDimFormalGroup A I) (i : I) :
    Curve.standard F i ∈ Curve.filtration F 1 ∧ Curve.standard F i ∉ Curve.filtration F 2 := by
  classical
  refine ⟨fun j m hm ↦ ?_, fun h ↦ ?_⟩
  · have : m = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hm
    subst this
    by_cases hj : j = i
    · subst hj; simp [Curve.standard]
    · simp [Curve.standard, hj]
  · have := h i (Finsupp.single () 1) (by simp)
    simp [Curve.standard, coeff_X] at this

/-- `𝒞¹(F; A)` is every curve (curves have `γ(0) = 0`), and the subgroups `𝒞ⁿ(F; A)` decrease
as `n` grows.
Catalogue: ht-def-curve-in-a-formal-group-law. -/
theorem Curve.filtration_one_eq_univ_and_antitone {A I : Type*} [CommRing A]
    (F : InfiniteDimFormalGroup A I) :
    Curve.filtration F 1 = Set.univ ∧ Antitone (Curve.filtration F) := by
  refine ⟨Set.eq_univ_of_forall fun γ i m hm ↦ ?_, fun m n hmn γ hγ i d hd ↦
    hγ i d (lt_of_lt_of_le hd hmn)⟩
  have : m = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hm
  subst this
  rw [coeff_zero_eq_constantCoeff_apply, Mor.constantCoeff_eq_zero γ i]
  exact (map_zero (coeff 0)).symm

/-- The homothety `(1)` is the identity.
Catalogue: ht-def-homothety-operator-on-curves-of-a-formal-group. -/
theorem Curve.homothety_one {A I : Type*} [CommRing A] {F : InfiniteDimFormalGroup A I}
    (γ : F.Curve) : γ.homothety 1 = γ := by
  refine Mor.ext (funext fun i ↦ ?_)
  change (Mor.toFun γ i).subst (fun _ : Unit ↦ C (1 : A) * X ()) = Mor.toFun γ i
  simp only [map_one, one_mul]
  exact congrFun subst_self _

/-- `(2)` applied to the curve `t²` is `4t²` (`γ(at)`, not `a γ(t)`).
Catalogue: ht-def-homothety-operator-on-curves-of-a-formal-group. -/
theorem Curve.homothety_two_sq :
    Mor.toFun (Curve.homothety (F := additiveLaw Unit) 2 curveSq) () = C 4 * X () ^ 2 := by
  have ha : HasSubst fun _ : Unit ↦ (C (2 : ℤ) * X () : MvPowerSeries Unit ℤ) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  change (X () ^ 2 : MvPowerSeries Unit ℤ).subst (fun _ : Unit ↦ C (2 : ℤ) * X ()) = _
  rw [subst_pow ha, subst_X ha, mul_pow, ← map_pow]
  norm_num

/-- `[1]_F(X) = X` is an endomorphism with linear term `1·X`, for every law `F`.
Catalogue: ht-def-endomorphism-of-a-formal-group-law. -/
theorem SMulEnd.nonempty_one {A I : Type*} [CommRing A] (F : InfiniteDimFormalGroup A I) :
    Nonempty (F.SMulEnd 1) :=
  ⟨{ Hom.id F with modEqDegree := fun i _ _ ↦ by simp [Hom.id, Mor.id] }⟩

/-- Non-instance: the identity `X` of the additive law is not `[2]_F`.
Catalogue: ht-def-endomorphism-of-a-formal-group-law. -/
theorem SMulEnd.not_exists_id_two :
    ¬ ∃ φ : (additiveLaw Unit).SMulEnd (2 : ℤ), φ.toFun = X := by
  classical
  rintro ⟨φ, hφ⟩
  have := φ.modEqDegree () (Finsupp.single () 1) (by simp)
  rw [hφ, coeff_C_mul, coeff_X, if_pos rfl] at this
  norm_num at this

/-- The zero-dimensional additive law is commutative (a helper instance). -/
instance additiveLaw_empty_isComm : (additiveLaw Empty).IsComm :=
  ⟨funext fun i ↦ i.elim⟩

/-- Degenerate case (dimension `0`): the zero-dimensional law has a Cartier–Dieudonné module.
Catalogue: ht-def-cartier-dieudonn-module. -/
theorem CartierDieudonneModule.nonempty_empty :
    Nonempty (CartierDieudonneModule (additiveLaw Empty)) :=
  ⟨{ verschiebung := fun n γ ↦ γ.reparam (X () ^ (n : ℕ)) (by simp)
     verschiebung_apply := fun _ _ ↦ rfl
     frobenius := fun _ γ ↦ γ
     frobenius_spec := fun _ _ ↦ by
       intro B g
       exact funext fun i ↦ i.elim }⟩

/-- `v_1 = id`.
Catalogue: ht-def-cartier-dieudonn-module. -/
theorem CartierDieudonneModule.verschiebung_one {A I : Type*} [CommRing A]
    {F : InfiniteDimFormalGroup A I} [F.IsComm] (M : F.CartierDieudonneModule) (γ : F.Curve) :
    M.verschiebung 1 γ = γ := by
  rw [M.verschiebung_apply]
  refine Mor.ext (funext fun i ↦ ?_)
  change (Mor.toFun γ i).subst (fun _ : Unit ↦ (X () : MvPowerSeries Unit A) ^ ((1 : ℕ+) : ℕ)) =
    Mor.toFun γ i
  simp only [PNat.one_coe, pow_one]
  exact congrFun subst_self _

/-- Non-instance: the non-commutative law `X_i + Y_i + X_0 Y_i` is not an object of `FGA`.
Catalogue: ht-def-the-category-fga-of-possibly-infinite-dimensional-formal-gro. -/
theorem FGA.law_ne_affineLaw (G : FGA.{0, 0} ℤ) (h : G.ι = ℕ) : h ▸ G.law ≠ affineLaw := by
  revert h
  rcases G with ⟨ι, law, hc⟩
  intro h
  cases h
  intro heq
  have e : law = affineLaw := heq
  subst e
  exact additive_isComm_and_affine_not_isComm.2 ‹_›

/-- Degenerate case (dimension `0`): `𝒞(F; A)` of a law with empty index set is a point.
Catalogue: ht-def-the-category-fga-of-possibly-infinite-dimensional-formal-gro. -/
theorem FGA.subsingleton_curveFunctor_obj (G : FGA.{0, 0} ℤ) [IsEmpty G.ι] :
    Subsingleton ((FGA.curveFunctor (A := ℤ)).obj G) :=
  Subsingleton.intro fun _ _ ↦ Mor.ext (funext fun i ↦ isEmptyElim i)

/-- The object of `FGA` given by the commutative additive law `X + Y` with the infinite index set
`ℕ` over `ℤ`.
See more: Hazewinkel, Formal Groups and Applications, (27.1.13). -/
def FGA.additive : FGA.{0, 0} ℤ where
  ι := ℕ
  law := additiveLaw ℕ
  isComm := additiveLaw_nat_isComm

private theorem subst₂_addLawOver {A I τ : Type*} [CommRing A] (a b : I → MvPowerSeries τ A) :
    subst₂ (fun i ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A)) a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × I) A) :
        MvPowerSeries (Fin 2 × I) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

variable (A I) in
/-- The additive formal group law `Ĝ_a`, `F(X, Y) = X + Y`, with index set `I` over `A`. -/
def addLawOver (A I : Type*) [CommRing A] : InfiniteDimFormalGroup A I where
  law i := X (0, i) + X (1, i)
  modEqDegree_law _ _ _ := rfl
  hasSubst_law := by
    classical
    refine ⟨fun s ↦ ?_, fun d ↦ (d.support.finite_toSet.image Prod.snd).subset fun i hi ↦ ?_⟩
    · rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]
      exact IsNilpotent.zero
    · by_contra hn
      apply hi
      rw [map_add, coeff_X, coeff_X, if_neg, if_neg, add_zero]
      · exact fun hd ↦ hn ⟨(1, i), by simp [hd], rfl⟩
      · exact fun hd ↦ hn ⟨(0, i), by simp [hd], rfl⟩
  assoc := by simp only [subst₂_addLawOver, add_assoc]

instance (A I : Type*) [CommRing A] : (addLawOver A I).IsComm :=
  ⟨by rw [addLawOver, subst₂_addLawOver]; funext i; exact add_comm _ _⟩

/-- `[a](X) = aX` as an element of `Mor(I, I)`. -/
def Mor.smulAdd {A : Type*} [CommRing A] (I : Type*) (a : A) : Mor A I I :=
  ⟨fun i ↦ C a * X i, fun _ ↦ by simp, HasSubst.X.mul_left _⟩

/-- `[a](X) = aX` is an endomorphism of `Ĝ_a`: `a(X + Y) = aX + aY`. -/
def Hom.smulAdd {A : Type*} [CommRing A] (I : Type*) (a : A) :
    Hom (addLawOver A I) (addLawOver A I) where
  toMor := Mor.smulAdd I a
  map_add := by
    refine Mor.ext (funext fun i ↦ ?_)
    change (C a * X i).subst (addLawOver A I).law = subst₂ (addLawOver A I).law
      (fun j ↦ (C a * X j).subst (Mor.var 0 : Mor A (Fin 2 × I) I).toFun)
      (fun j ↦ (C a * X j).subst (Mor.var 1 : Mor A (Fin 2 × I) I).toFun) i
    have hL : HasSubst fun i : I ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A) :=
      (addLawOver A I).hasSubst_law
    rw [addLawOver, subst₂_addLawOver]
    simp only [Pi.add_apply]
    rw [subst_mul hL, subst_X hL,
      subst_mul (Mor.var 0).hasSubst, subst_X (Mor.var 0).hasSubst,
      subst_mul (Mor.var 1).hasSubst, subst_X (Mor.var 1).hasSubst]
    simp [Mor.var, mul_add]

/-- `[a]_F(X) = aX` for the additive law. -/
def SMulEnd.smulAdd {A : Type*} [CommRing A] (I : Type*) (a : A) : (addLawOver A I).SMulEnd a where
  toHom := Hom.smulAdd I a
  modEqDegree _ _ _ := rfl

/-- A positive instance: `[a](X) = aX` is a homomorphism `Ĝ_a → Ĝ_a` of the additive law with any
index set, for every `a`.
Catalogue: ht-def-homomorphism-of-formal-group-laws-2. -/
theorem Hom.exists_smul_addLawOver {A I : Type*} [CommRing A] (a : A) :
    ∃ φ : Hom (addLawOver A I) (addLawOver A I), φ.toFun = fun i ↦ C a * X i :=
  ⟨Hom.smulAdd I a, rfl⟩

/-- `[a]_F(X) = aX` for the additive law `F(X, Y) = X + Y`.
Catalogue: ht-def-endomorphism-of-a-formal-group-law. -/
theorem SMulEnd.exists_addLawOver {A I : Type*} [CommRing A] (a : A) :
    ∃ φ : (addLawOver A I).SMulEnd a, φ.toFun = fun i ↦ C a * X i :=
  ⟨SMulEnd.smulAdd I a, rfl⟩

/-- The operator `[a]` on `𝒞(Ĝ_a; A)` induced by `[a]_F(X) = aX` is `γ ↦ aγ`: the `i`-th component
of `[a]γ = [a]_F(γ(t))` is `a γ_i(t)`.
Catalogue: ht-def-endomorphism-of-a-formal-group-law. -/
theorem SMulEnd.curveMap_smulAdd {A I : Type*} [CommRing A] (a : A)
    (γ : (addLawOver A I).Curve) (i : I) :
    Mor.toFun ((SMulEnd.smulAdd I a).curveMap γ) i = C a * Mor.toFun γ i := by
  change (C a * X i : MvPowerSeries I A).subst (Mor.toFun γ) = _
  rw [subst_mul (Mor.hasSubst γ), subst_C, subst_X (Mor.hasSubst γ)]

/-- Convergence in `Mor(I, J)`: eventual agreement of each coefficient, uniformly in `j`. -/
private theorem Mor.tendsto_nhds_iff {A I J ι : Type*} [CommRing A] {l : Filter ι}
    (u : ι → Mor A I J) (γ : Mor A I J) :
    Filter.Tendsto u l (nhds γ) ↔
      ∀ n : I →₀ ℕ, ∀ᶠ x in l, ∀ j, coeff n ((u x).toFun j) = coeff n (γ.toFun j) := by
  let : TopologicalSpace (J → A) := ⊥
  have : DiscreteTopology (J → A) := ⟨rfl⟩
  change Filter.Tendsto _ _ (@nhds _ (⨅ n : I →₀ ℕ, TopologicalSpace.induced
    (fun α : Mor A I J ↦ fun j ↦ coeff n (α.toFun j)) ⊥) γ) ↔ _
  rw [nhds_iInf, Filter.tendsto_iInf]
  refine forall_congr' fun n ↦ ?_
  rw [nhds_induced, nhds_discrete, Filter.tendsto_comap_iff, Filter.tendsto_pure]
  simp only [Function.comp_def, funext_iff]

private theorem toFun_add_addLawOver {A I : Type*} [CommRing A] (γ δ : (addLawOver A I).Curve) :
    Mor.toFun (γ + δ) = Mor.toFun γ + Mor.toFun δ :=
  subst₂_addLawOver (Mor.toFun γ) (Mor.toFun δ)

private theorem toFun_standard_reparam {A : Type*} [CommRing A] (φ : MvPowerSeries Unit A)
    (hφ : φ.constantCoeff = 0) :
    Mor.toFun ((Curve.standard (addLawOver A Unit) ()).reparam φ hφ) () = φ := by
  change (if () = () then X () else 0 : MvPowerSeries Unit A).subst (fun _ : Unit ↦ φ) = φ
  rw [if_pos rfl, subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ hφ)]

private theorem constantCoeff_vTerm (a : ℤ) (n : ℕ+) :
    constantCoeff (C a * X () ^ (n : ℕ) : MvPowerSeries Unit ℤ) = 0 := by
  simp only [map_mul, map_pow, constantCoeff_X, zero_pow n.ne_zero, mul_zero]

/-- The `F`-sum `Σ^F_{(n, i) ∈ l} δ(a_n tⁿ)` in `𝒞(Ĝ_a; ℤ)`, folded as in `IsVBasis`. -/
private abbrev vSum (a : ℕ+ → Unit → ℤ) (l : List (ℕ+ × Unit)) : (addLawOver ℤ Unit).Curve :=
  l.foldr (fun p σ ↦ (Curve.standard (addLawOver ℤ Unit) p.2).reparam
    (C (a p.1 p.2) * X () ^ (p.1 : ℕ)) (constantCoeff_vTerm _ p.1) + σ) 0

/-- The `F`-sum over `l` of the `δ(a_n tⁿ)` in `𝒞(Ĝ_a; ℤ)` is the series `Σ_{n ∈ l} a_n tⁿ`. -/
private theorem toFun_vSum (a : ℕ+ → Unit → ℤ) (l : List (ℕ+ × Unit)) :
    Mor.toFun (vSum a l) () =
      (l.map fun p ↦ (C (a p.1 p.2) * X () ^ (p.1 : ℕ) : MvPowerSeries Unit ℤ)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨n, ⟨⟩⟩ := p
    refine (congrFun (toFun_add_addLawOver _ (vSum a l)) ()).trans ?_
    rw [Pi.add_apply, ih, toFun_standard_reparam, List.map_cons, List.sum_cons]

private theorem coeff_vBasisSum (a : ℕ+ → Unit → ℤ) (s : Finset (ℕ+ × Unit)) (m : ℕ+)
    (hs : (m, ()) ∈ s) :
    coeff (Finsupp.single () (m : ℕ))
      (∑ p ∈ s, C (a p.1 p.2) * X () ^ (p.1 : ℕ) : MvPowerSeries Unit ℤ) = a m () := by
  classical
  rw [map_sum, Finset.sum_eq_single (m, ())]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · rintro ⟨k, u⟩ _ hk
    rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
    intro h
    have hmk : (m : ℕ) = k := by simpa using congrArg (fun d : Unit →₀ ℕ ↦ d ()) h
    exact hk (Prod.ext (PNat.coe_inj.1 hmk).symm rfl)
  · exact fun h ↦ absurd hs h

private theorem coeff_zero_vBasisSum (a : ℕ+ → Unit → ℤ) (s : Finset (ℕ+ × Unit)) :
    coeff 0 (∑ p ∈ s, C (a p.1 p.2) * X () ^ (p.1 : ℕ) : MvPowerSeries Unit ℤ) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_sum]
  exact Finset.sum_eq_zero fun p _ ↦ constantCoeff_vTerm _ p.1

/-- The partial sums `Σ^F_{(n, i) ∈ s} δ(a_n tⁿ)` in `𝒞(Ĝ_a; ℤ)` converge to `γ` exactly when
`a_n` is the coefficient of `tⁿ` in `γ` for every `n ≥ 1`. -/
private theorem tendsto_vBasisSum_iff (a : ℕ+ → Unit → ℤ) (γ : (addLawOver ℤ Unit).Curve) :
    Filter.Tendsto (fun s : Finset (ℕ+ × Unit) ↦ vSum a s.toList) Filter.atTop (nhds γ) ↔
      ∀ n : ℕ+, a n () = coeff (Finsupp.single () (n : ℕ)) (Mor.toFun γ ()) := by
  classical
  have hsum (s : Finset (ℕ+ × Unit)) (j : Unit) : Mor.toFun (vSum a s.toList) j =
      ∑ p ∈ s, C (a p.1 p.2) * X () ^ (p.1 : ℕ) := by
    rw [toFun_vSum, Finset.sum_map_toList]
  have hmem (m : ℕ+) : ∀ᶠ s in (Filter.atTop : Filter (Finset (ℕ+ × Unit))), (m, ()) ∈ s :=
    Filter.eventually_atTop.2 ⟨{(m, ())}, fun s hs ↦ hs (Finset.mem_singleton_self _)⟩
  refine (Mor.tendsto_nhds_iff (A := ℤ) _ γ).trans ⟨fun h n ↦ ?_, fun h d ↦ ?_⟩
  · obtain ⟨s, hs, hn⟩ := ((h (Finsupp.single () (n : ℕ))).and (hmem n)).exists
    rw [← coeff_vBasisSum a s n hn, ← hs (), hsum]
  · obtain ⟨m, rfl⟩ : ∃ m, d = Finsupp.single () m := ⟨d (), Finsupp.unique_single d⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine Filter.Eventually.of_forall fun s j ↦ ?_
      rw [Finsupp.single_zero, hsum, coeff_zero_vBasisSum, coeff_zero_eq_constantCoeff_apply,
        Mor.constantCoeff_eq_zero γ j]
    · refine (hmem ⟨m, hm⟩).mono fun s hs j ↦ ?_
      cases j
      rw [hsum]
      exact (coeff_vBasisSum a s ⟨m, hm⟩ hs).trans (h ⟨m, hm⟩)

/-- The standard curve `δ(t) = t` is a V-basis of `𝒞(Ĝ_a; ℤ)`: every curve `γ(t) = Σ c_n tⁿ` is
uniquely the convergent sum `Σ^F_n V_n⟨a_n⟩δ`, namely for `a_n = c_n`.
Catalogue: ht-def-the-standard-curves-delta-i-t-and-a-v-basis-for-c-f-a. -/
theorem Curve.isVBasis_standard_addLawOver :
    IsVBasis (addLawOver ℤ Unit) (Curve.standard (addLawOver ℤ Unit)) := by
  intro γ
  refine ⟨fun n _ ↦ coeff (Finsupp.single () (n : ℕ)) (Mor.toFun γ ()), ?_, ?_⟩
  · have := (tendsto_vBasisSum_iff
      (fun n _ ↦ coeff (Finsupp.single () (n : ℕ)) (Mor.toFun γ ())) γ).2 fun _ ↦ rfl
    exact this
  · intro a ha
    funext n u
    cases u
    exact (tendsto_vBasisSum_iff a γ).1 ha n

/-- Test (`m = 1`): for `δ_1(t) = t` the partial sums with `a_{1,1} = 1` and `a_{n,1} = 0`
(`n > 1`) converge to the curve `δ_1` itself.
Catalogue: ht-def-the-standard-curves-delta-i-t-and-a-v-basis-for-c-f-a. -/
theorem Curve.tendsto_standard_vBasis :
    Filter.Tendsto (fun s : Finset (ℕ+ × Unit) ↦
      s.toList.foldr (fun p (σ : (addLawOver ℤ Unit).Curve) ↦
        (Curve.standard (addLawOver ℤ Unit) p.2).reparam
          (C (if p.1 = 1 then 1 else 0) * X () ^ (p.1 : ℕ)) (constantCoeff_vTerm _ p.1) + σ)
        (0 : (addLawOver ℤ Unit).Curve))
      Filter.atTop (nhds (Curve.standard (addLawOver ℤ Unit) ())) := by
  classical
  refine (tendsto_vBasisSum_iff (fun n _ ↦ if n = 1 then 1 else 0) _).2 fun n ↦ ?_
  change _ = coeff (Finsupp.single () (n : ℕ)) (if () = () then X () else 0)
  rw [if_pos rfl, coeff_X]
  by_cases hn : n = 1
  · rw [if_pos hn, if_pos (by rw [hn, PNat.one_coe])]
  · rw [if_neg hn, if_neg]
    intro h
    have h1 : (n : ℕ) = 1 := by simpa using congrArg (fun d : Unit →₀ ℕ ↦ d ()) h
    exact hn (PNat.coe_eq_one_iff.1 h1)

open Polynomial in
/-- `Σ_{k < n} ζ^{km}` is `n` when `n ∣ m` and `0` otherwise, `ζ` the root of `Φ_n` over `ℚ`. -/
private theorem sum_root_pow (n : ℕ+) (m : ℕ) :
    ∑ k ∈ Finset.range n, (AdjoinRoot.root (cyclotomic (n : ℕ) ℚ)) ^ (k * m) =
      if (n : ℕ) ∣ m then ((n : ℕ) : AdjoinRoot (cyclotomic (n : ℕ) ℚ)) else 0 := by
  have : Fact (Irreducible (cyclotomic (n : ℕ) ℚ)) := ⟨cyclotomic.irreducible_rat n.pos⟩
  set B := AdjoinRoot (cyclotomic (n : ℕ) ℚ)
  have : NeZero ((n : ℕ) : B) := ⟨by
    rw [← map_natCast (algebraMap ℚ B)]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 n.ne_zero)⟩
  have hprim : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic (n : ℕ) ℚ)) n := by
    refine (Polynomial.isRoot_cyclotomic_iff).1 ?_
    rw [IsRoot, ← map_cyclotomic (n : ℕ) (algebraMap ℚ B), eval_map]
    exact AdjoinRoot.eval₂_root _
  set x := AdjoinRoot.root (cyclotomic (n : ℕ) ℚ) ^ m with hx
  have hk (k : ℕ) : AdjoinRoot.root (cyclotomic (n : ℕ) ℚ) ^ (k * m) = x ^ k := by
    rw [hx, ← pow_mul, mul_comm]
  simp_rw [hk]
  split_ifs with h
  · rw [show x = 1 from (hprim.pow_eq_one_iff_dvd m).2 h]
    simp
  · have hx1 : x ≠ 1 := fun h' ↦ h ((hprim.pow_eq_one_iff_dvd m).1 h')
    have h1 : x ^ (n : ℕ) = 1 := by rw [hx, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    have := geom_sum_mul x n
    rw [h1, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hx1)

private theorem foldr_add {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) (c : M) :
    (List.range N).foldr (fun k σ ↦ g k + σ) c = ∑ k ∈ Finset.range N, g k + c := by
  induction N generalizing c with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih,
      Finset.sum_range_succ, add_assoc]

/-- `f_n γ(t) = n Σ_m c_{nm} tᵐ` for `γ(t) = Σ_m c_m tᵐ`, as an element of `Mor(1, I)`. -/
def Mor.frobAdd {I : Type*} (n : ℕ+) (γ : Mor ℚ Unit I) : Mor ℚ Unit I :=
  have h0 (i : I) : constantCoeff (fun d ↦ (n : ℚ) * coeff ((n : ℕ) • d) (γ.toFun i) :
      MvPowerSeries Unit ℚ) = 0 := by
    change (n : ℚ) * coeff ((n : ℕ) • 0) (γ.toFun i) = 0
    rw [smul_zero, coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero, mul_zero]
  ⟨fun i ↦ (fun d ↦ (n : ℚ) * coeff ((n : ℕ) • d) (γ.toFun i) : MvPowerSeries Unit ℚ), h0,
    ⟨fun i ↦ by rw [h0]; exact IsNilpotent.zero, fun d ↦
      (γ.hasSubst.coeff_zero ((n : ℕ) • d)).subset fun i hi h ↦ hi (by
        change (n : ℚ) * _ = 0
        rw [h, mul_zero])⟩⟩

/-- `f_n` on the curves `𝒞(Ĝ_a; ℚ)`. -/
def Curve.frobAdd {I : Type*} (n : ℕ+) (γ : (addLawOver ℚ I).Curve) : (addLawOver ℚ I).Curve :=
  Mor.frobAdd n γ

theorem Curve.coeff_frobAdd {I : Type*} (n : ℕ+) (γ : (addLawOver ℚ I).Curve) (i : I)
    (d : Unit →₀ ℕ) :
    coeff d (Mor.toFun (Curve.frobAdd n γ) i) = (n : ℚ) * coeff ((n : ℕ) • d) (Mor.toFun γ i) :=
  rfl

/-- The Cartier–Dieudonné module `𝒞(Ĝ_a; ℚ)` of the additive law with index set `I`:
`v_n γ(t) = γ(tⁿ)` and `f_n γ(t) = n Σ_m c_{nm} tᵐ`. -/
def CartierDieudonneModule.additive (I : Type*) : (addLawOver ℚ I).CartierDieudonneModule where
  verschiebung n γ := γ.reparam (X () ^ (n : ℕ)) (by simp)
  verschiebung_apply _ _ := rfl
  frobenius := Curve.frobAdd
  frobenius_spec n γ := by
    intro B g
    have hlaw : (fun i ↦ map (algebraMap ℚ B) ((addLawOver ℚ I).law i)) =
        fun i ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) B) :=
      funext fun i ↦ by simp [addLawOver]
    rw [hlaw]
    simp only [subst₂_addLawOver]
    rw [foldr_add, ← Finset.sum_range_succ, Nat.sub_add_cancel n.pos]
    have ha : HasSubst fun _ : Unit ↦ (X () ^ (n : ℕ) : MvPowerSeries Unit B) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by simp
    funext i
    refine MvPowerSeries.ext fun e ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, e = Finsupp.single () m := ⟨e (), Finsupp.unique_single e⟩
    rw [Finset.sum_apply, map_sum, coeff_subst ha]
    simp only [g, coeff_rescale, Finsupp.prod_single_index, coeff_map, pow_zero]
    have hterm (d : Unit →₀ ℕ) : coeff (Finsupp.single () m)
        (d.prod fun _ e ↦ (X () ^ (n : ℕ)) ^ e : MvPowerSeries Unit B) =
          if m = n * d () then 1 else 0 := by
      conv_lhs => rw [Finsupp.unique_single d, Finsupp.prod_single_index (by simp), ← pow_mul,
        coeff_X_pow]
      simp
    simp_rw [hterm]
    simp_rw [← pow_mul]
    rw [← Finset.sum_mul, sum_root_pow]
    split_ifs with h
    · obtain ⟨q, rfl⟩ := h
      rw [finsum_eq_single _ (Finsupp.single () q)]
      · simp only [Finsupp.single_eq_same, if_true, smul_eq_mul, mul_one]
        rw [Curve.coeff_frobAdd, Finsupp.smul_single, smul_eq_mul, map_mul, map_natCast]
      · intro d hd
        have : n * d () ≠ n * q := fun h' ↦ hd (by
          rw [Finsupp.unique_single d, Nat.eq_of_mul_eq_mul_left n.pos h'])
        rw [if_neg (Ne.symm this), smul_zero]
    · rw [zero_mul]
      refine (finsum_congr fun d ↦ ?_).trans finsum_zero
      rw [if_neg fun h' ↦ h ⟨d (), h'⟩, smul_zero]

/-- The endomorphism `[2](X) = 2X` of the one-dimensional additive law `Ĝ_a` over `ℤ`, a
homomorphism `Ĝ_a → Ĝ_a` of (27.1.1)-(27.1.2).
See more: Hazewinkel, Formal Groups and Applications, (27.1.1)-(27.1.2). -/
def Hom.twoAdditive : Hom (addLawOver ℤ (Fin 1)) (addLawOver ℤ (Fin 1)) :=
  Hom.smulAdd (Fin 1) 2

/-- `[2]_F(X) = 2X` for the one-dimensional additive law `F(X, Y) = X + Y` over `ℤ` (the formula `[a]_F(X) = aX` at `a = 2`).
See more: Hazewinkel, Formal Groups and Applications, I.1.4. -/
def SMulEnd.twoAdditive : (addLawOver ℤ (Fin 1)).SMulEnd 2 :=
  SMulEnd.smulAdd (Fin 1) 2

/-- The Cartier–Dieudonné module `𝒞(Ĝ_a; ℚ)` of the one-dimensional additive law over `ℚ`:
`v_n γ(t) = γ(tⁿ)`, `f_n γ(t) = n Σ_m c_{nm} tᵐ`.
See more: Hazewinkel, Formal Groups and Applications, §26.1, unnumbered definition. -/
def cdmAdditive : (addLawOver ℚ (Fin 1)).CartierDieudonneModule :=
  CartierDieudonneModule.additive (Fin 1)

/-- `f_2` is not the zero operator on `𝒞(Ĝ_a; ℚ)`: `f_2(t²) = 2t`. -/
theorem cdmAdditive_frobenius_two_sq :
    Mor.toFun (cdmAdditive.frobenius 2
      (⟨fun _ ↦ X () ^ 2, fun _ ↦ by simp, hasSubst_of_constantCoeff_zero fun _ ↦ by simp⟩ :
        Mor ℚ Unit (Fin 1))) 0 = C 2 * X () := by
  classical
  refine MvPowerSeries.ext fun e ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, e = Finsupp.single () m := ⟨e (), Finsupp.unique_single e⟩
  change ((2 : ℕ+) : ℚ) * coeff ((2 : ℕ) • Finsupp.single () m) (X () ^ 2) = _
  rw [Finsupp.smul_single, coeff_X_pow, coeff_C_mul, coeff_X]
  by_cases hm : m = 1
  · subst hm; simp
  · rw [if_neg (by simpa using hm), if_neg (by simpa using hm)]
    simp

end InfiniteDimFormalGroup

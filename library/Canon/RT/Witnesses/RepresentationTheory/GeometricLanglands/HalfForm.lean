import Canon.RepresentationTheory.GeometricLanglands.HalfForm
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.HalfForm

/-- `H¹(X, μ₂) = J[2] = (Z/2)²` for `X` of genus `1`: classes of `μ₂`-torsors; theta
characteristics form a torsor under it, identified with it by a base point. -/
abbrev J2 := ZMod 2 × ZMod 2

theorem J2.add_self (a : J2) : a + a = 0 := by revert a; decide

/-- The twist `E ↦ E · α(L₂/L₁)` for `Z = μ₂` (`α = id`): translation by `L₂ - L₁`. -/
def twist (L₁ L₂ : J2) : Discrete J2 ⥤ Discrete J2 :=
  Discrete.functor fun E => ⟨E + (L₂ - L₁)⟩

/-- `Z tors^θ(X)` for `Z = μ₂`, `X` of genus `1`, on classes. -/
def sl2Twist : TorsorTwist (Discrete J2) J2 where
  tw := twist
  mul L₁ L₂ L₃ := NatIso.ofComponents
    (fun E => Discrete.eqToIso (show E.as + (L₃ - L₂) + (L₂ - L₁) = E.as + (L₃ - L₁) by abel))
    (fun _ => Subsingleton.elim _ _)
  one L := NatIso.ofComponents (fun E => Discrete.eqToIso (show E.as = E.as + (L - L) by simp))
    (fun _ => Subsingleton.elim _ _)
  mul_assoc _ _ _ _ _ := Subsingleton.elim _ _
  one_mul _ _ _ := Subsingleton.elim _ _
  mul_one _ _ _ := Subsingleton.elim _ _

/-- Classes of line bundles on `Bun_G`: a degree and a `μ₂`-class. -/
abbrev Pic := Discrete (Multiplicative (ℤ × J2))

/-- `ω̃ = ω̃_{Bun_G}`, of degree `2` and trivial `μ₂`-class. -/
abbrev omegaT : Pic := ⟨Multiplicative.ofAdd (2, 0)⟩

theorem leftTensorPow_as (M : Pic) (n : ℕ) : (leftTensorPow M n).as = M.as ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => exact (congrArg (· * M.as) ih).trans (pow_succ _ _).symm

/-- A class `(d, c)` is a square root of `(2d, 0)`. -/
theorem sq_eq (d : ℤ) (c : J2) :
    (Multiplicative.ofAdd (d, c) : Multiplicative (ℤ × J2)) ^ 2 =
      Multiplicative.ofAdd (2 * d, 0) := by
  rw [← ofAdd_nsmul]
  exact congrArg _ (Prod.ext (show 2 • d = 2 * d by rw [two_nsmul, two_mul])
    (show 2 • c = 0 by rw [two_nsmul, J2.add_self]))

/-- `ℓ_E`: the `μ₂`-torsor `E` as the level-`1` root `ℓ_E^{⊗ 2} ≅ 𝟙` of class `(0, E)`. -/
def ellE : Discrete J2 ⥤ TorsionSquareRoot (𝟙_ Pic) :=
  Discrete.functor fun E => ⟨⟨Multiplicative.ofAdd (0, E)⟩, 1, Nat.one_pos,
    Discrete.eqToIso (by
      rw [leftTensorPow_as, leftTensorPow_as, sq_eq]
      rfl)⟩

/-- `λ⁰_L = f^*Pf_L` for the theta characteristic `L`: class `(1, L)`, `λ⁰_L ⊗ λ⁰_L ≅ ω̃`. -/
def lamZero (L : J2) : SquareRoot omegaT :=
  ⟨⟨Multiplicative.ofAdd (1, L)⟩, Discrete.eqToIso (by
    show Multiplicative.ofAdd ((1 : ℤ), L) * Multiplicative.ofAdd (1, L) = _
    rw [← sq, sq_eq]
    rfl)⟩

/-- `λ_{E.L}`: class `(1, E + L)`, a level-`1` root of `ω̃`. -/
def lamObj (E L : J2) : TorsionSquareRoot omegaT :=
  ⟨⟨Multiplicative.ofAdd (1, E + L)⟩, 1, Nat.one_pos, Discrete.eqToIso (by
    rw [leftTensorPow_as, leftTensorPow_as, sq_eq]
    rfl)⟩

/-- A morphism of `μ∞tors^θ` between roots of the same class. -/
def torsHom {K : Pic} {x y : TorsionSquareRoot K} (h : x.root = y.root) : x ⟶ y :=
  ⟨eqToIso h, 1, Nat.one_pos, fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem torsHom_ext {K : Pic} {x y : TorsionSquareRoot K} (f g : x ⟶ y) : f = g :=
  TorsionSquareRoot.Hom.ext (Iso.ext (Subsingleton.elim _ _))

/-- The functor (211) `λ : Z tors^θ(X) ⥤ μ∞tors^θ(Bun_G)`, `E.L ↦ ℓ_E ⊗ λ⁰_L`, for `Z = μ₂` and
`X` of genus `1`, on classes, with `λ_{E.L} ≅ ℓ_E · λ⁰_L` (beilinson-drinfeld-hitchin, eq. (211),
§4.4.3).
Catalogue: rt-con-canonical-ell-affine-functor-lambda-ztors-theta-mu-infinity-. -/
def sl2HalfFormFunctor : sl2Twist.HalfFormFunctor ellE lamZero where
  toFunctor :=
    { obj x := lamObj x.tors.as x.theta
      map {x y} f := torsHom (by
        have e : x.tors.as = y.tors.as + (y.theta - x.theta) := Discrete.eq_of_hom f
        show (⟨Multiplicative.ofAdd (1, x.tors.as + x.theta)⟩ : Pic) =
          ⟨Multiplicative.ofAdd (1, y.tors.as + y.theta)⟩
        rw [e, add_assoc, sub_add_cancel])
      map_id _ := torsHom_ext _ _
      map_comp _ _ := torsHom_ext _ _ }
  objIso x :=
    have h : (lamObj x.tors.as x.theta).root =
        ((ellE.obj x.tors).mulSquareRoot (lamZero x.theta)).root :=
      congrArg Discrete.mk (by
        show Multiplicative.ofAdd ((1 : ℤ), x.tors.as + x.theta) =
          Multiplicative.ofAdd ((0 : ℤ), x.tors.as) * Multiplicative.ofAdd (1, x.theta)
        rw [← ofAdd_add]
        simp)
    ⟨torsHom h, torsHom h.symm, torsHom_ext _ _, torsHom_ext _ _⟩
  map_vertical _ _ _ _ := Subsingleton.elim _ _

/-- Distinct torsors over one theta characteristic give distinct `λ_{E.L}`. -/
theorem sl2HalfFormFunctor_root_injective (L : J2) :
    Function.Injective fun E : J2 => (sl2HalfFormFunctor.toFunctor.obj ⟨⟨E⟩, L⟩).root := by
  intro E E' h
  have h' : E + L = E' + L := congrArg (fun z : Pic => (Multiplicative.toAdd z.as).2) h
  exact add_right_cancel h'

section Curve

open AlgebraicGeometry HopfAlgebra

variable (k : Type u) [Field k]

/-- The Laurent expansion `t⁻¹` of the coordinate `u` of `𝔸¹ = ℙ¹ ∖ ∞` at `∞`. -/
abbrev tInv : LaurentSeries k := HahnSeries.single (-1 : ℤ) (1 : k)

/-- The Laurent expansion at `∞` of a polynomial `p(u)` is `p(t⁻¹)`. -/
theorem coeff_aeval_tInv (p : Polynomial k) (i : ℤ) :
    (Polynomial.aeval (tInv k) p).coeff i = if 0 < i then 0 else p.coeff (-i).toNat := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
    split_ifs
    · rw [add_zero]
    · rfl
  | monomial n a =>
    rw [Polynomial.aeval_monomial, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
      HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single, HahnSeries.coeff_single,
      Polynomial.coeff_monomial, mul_one, zero_add, nsmul_eq_mul, mul_neg, mul_one]
    split_ifs <;> first | rfl | omega

/-- Every Laurent series is `p(t⁻¹) + q(t)` with `p` a polynomial and `q` a power series. -/
theorem exists_aeval_tInv_add (f : LaurentSeries k) : ∃ (p : Polynomial k) (q : PowerSeries k),
    f = Polynomial.aeval (tInv k) p + LaurentSeries.ofPowerSeriesAlgHom k k q := by
  obtain ⟨N, hN⟩ : ∃ N, N = (-f.order).toNat := ⟨_, rfl⟩
  let p : Polynomial k := ∑ n ∈ Finset.range (N + 1), Polynomial.monomial n (f.coeff (-(n : ℤ)))
  have hp : ∀ m, p.coeff m = if m < N + 1 then f.coeff (-(m : ℤ)) else 0 := by
    intro m
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hg : ∀ i < 0, (f - Polynomial.aeval (tInv k) p).coeff i = 0 := by
    intro i hi
    rw [HahnSeries.coeff_sub, coeff_aeval_tInv, if_neg (by omega), hp]
    split_ifs with h
    · rw [Int.toNat_of_nonneg (by omega), neg_neg, sub_self]
    · rw [sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  refine ⟨p, PowerSeries.mk fun m => (f - Polynomial.aeval (tInv k) p).coeff m, ?_⟩
  have e : LaurentSeries.ofPowerSeriesAlgHom k k
      (PowerSeries.mk fun m => (f - Polynomial.aeval (tInv k) p).coeff m) =
        f - Polynomial.aeval (tInv k) p := by
    refine HahnSeries.ext (funext fun i => ?_)
    change ((PowerSeries.mk fun m => (f - Polynomial.aeval (tInv k) p).coeff m :
      PowerSeries k) : LaurentSeries k).coeff i = _
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · rw [hg i h]
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega
  rw [e, add_sub_cancel]

/-- The Laurent expansion at `∞` of the functions on `𝔸¹ = ℙ¹ ∖ ∞`, `u ↦ t⁻¹`. -/
def affineLineExpansion : Polynomial k →ₐ[k] (PUnit.{u + 1} → LaurentSeries k) :=
  (Pi.constAlgHom k PUnit (LaurentSeries k)).comp (Polynomial.aeval (tInv k))

/-- `ℙ¹ ∖ ∞ = 𝔸¹` as a punctured curve: `A = k[u]`, `S = {∞}`, `ε u = t⁻¹`; here
`A + k[[t]] = k((t))` (`H¹(ℙ¹, O) = 0`). -/
def affineLine : PuncturedCurve k PUnit.{u + 1} where
  A := Polynomial k
  ε := affineLineExpansion k
  injective p q hpq := Polynomial.ext fun n => by
    have e := congrArg (fun f => HahnSeries.coeff (f PUnit.unit) (-(n : ℤ))) hpq
    change (Polynomial.aeval (tInv k) p).coeff (-(n : ℤ)) =
      (Polynomial.aeval (tInv k) q).coeff (-(n : ℤ)) at e
    rw [coeff_aeval_tInv, coeff_aeval_tInv, if_neg (by omega), if_neg (by omega), neg_neg,
      Int.toNat_natCast] at e
    exact e
  finiteDimensional_cokernel := by
    have htop : Submodule.span k (Set.range (affineLineExpansion k) ∪
        Set.range (AlgHom.compLeft (LaurentSeries.ofPowerSeriesAlgHom k k) PUnit.{u + 1})) = ⊤ := by
      refine eq_top_iff.2 fun f _ => ?_
      obtain ⟨p, q, hpq⟩ := exists_aeval_tInv_add k (f PUnit.unit)
      have e : f = affineLineExpansion k p +
          AlgHom.compLeft (LaurentSeries.ofPowerSeriesAlgHom k k) PUnit.{u + 1} fun _ => q :=
        funext fun _ => hpq
      rw [e]
      exact add_mem (Submodule.subset_span (Or.inl ⟨p, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨_, rfl⟩))
    rw [htop]
    infer_instance
  regular a ha := by
    obtain ⟨q, hq⟩ := ha PUnit.unit
    refine ⟨a.coeff 0, Polynomial.ext fun n => ?_⟩
    rw [Polynomial.algebraMap_eq, Polynomial.coeff_C]
    split_ifs with hn
    · rw [hn]
    · have e := congrArg (fun f => HahnSeries.coeff f (-(n : ℤ))) hq
      change ((q : PowerSeries k) : LaurentSeries k).coeff (-(n : ℤ)) =
        (Polynomial.aeval (tInv k) a).coeff (-(n : ℤ)) at e
      rw [PowerSeries.coeff_coe, coeff_aeval_tInv, if_pos (by omega), if_neg (by omega), neg_neg,
        Int.toNat_natCast] at e
      exact e

/-- `G_m(R) = Rˣ`: a point `g : k[T, T⁻¹] → R` goes to `g(T)`, inverse `g⁻¹(T)` (`T` is
group-like, so convolution evaluates at `T` multiplicatively). -/
def gmPointValue (R : Type u) [CommRing R] [Algebra k R] :
    Points k (LaurentPolynomial k) R →* Rˣ where
  toFun g := ⟨g.val (LaurentPolynomial.T 1), g.inv (LaurentPolynomial.T 1), by
      have e : (g.val * g.inv) (LaurentPolynomial.T 1) =
          (1 : WithConv (LaurentPolynomial k →ₐ[k] R)) (LaurentPolynomial.T 1) := by
        rw [g.val_inv]
      rwa [AlgHom.convMul_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.lift_tmul,
        AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one] at e,
    by
      have e : (g.inv * g.val) (LaurentPolynomial.T 1) =
          (1 : WithConv (LaurentPolynomial k →ₐ[k] R)) (LaurentPolynomial.T 1) := by
        rw [g.inv_val]
      rwa [AlgHom.convMul_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.lift_tmul,
        AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one] at e⟩
  map_one' := Units.ext (by simp [LaurentPolynomial.counit_T])
  map_mul' g h := Units.ext (by simp [AlgHom.convMul_apply, LaurentPolynomial.comul_T])

end Curve

section Torsor

open AlgebraicGeometry HopfAlgebra

/-- The field `F₃`. -/
abbrev F3 := ZMod 3

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The coordinate ring `F₃[T, T⁻¹]` of `G_m`. -/
abbrev GmF3 := LaurentPolynomial F3

/-- `μ∞(F₃) = F₃ˣ`. -/
abbrev MuInf := CommGroup.torsion F3ˣ

/-- The value at `∞`: `G(O_S) = F₃[[t]]ˣ → G(F₃) = F₃ˣ = μ∞(F₃)`, `g ↦ g(T)(0)`. -/
def valueAtInfinity : SemilocalArcGroup F3 GmF3 PUnit.{1} F3 →* MuInf :=
  ((Units.map ((PowerSeries.constantCoeff (R := F3)).comp
    (Pi.evalRingHom (fun _ : PUnit.{1} => PowerSeries F3) PUnit.unit)).toMonoidHom).comp
      (gmPointValue F3 (PUnit.{1} → PowerSeries F3))).codRestrict _
    fun _ => (CommGroup.mem_torsion ..).2 (isOfFinOrder_of_finite _)

/-- `ℓ_S E` on the uniformized `Bun_{G_m,∞}` of `ℙ¹_{F₃}` at `R = F₃`: the trivial
`μ∞`-torsor, `o ∈ G(O_S)` acting `ℓ_x → ℓ_{o • x}` by the value of `o` at `∞`
(beilinson-drinfeld-hitchin, §4.1.7). `S = {∞}` is the one-point puncture of the
standard uniformization.
Catalogue: rt-con-pulled-back-torsor-se-bung-s-lifted-g-action. -/
def gmArcTorsor : ArcEquivariantTorsor F3 GmF3 PUnit.{1} (affineLine F3) F3 where
  toFunctor :=
    { obj _ := Action.ofMulAction MuInf MuInf
      map f := ⟨↾fun a : MuInf => a * valueAtInfinity f.1, fun g => by
        ext a
        exact mul_assoc (g : MuInf) (a : MuInf) _⟩
      map_id x := by
        ext a
        revert a
        show ∀ a : MuInf, a * valueAtInfinity (𝟙 x : x ⟶ x).1 = a
        intro a
        rw [ActionCategory.id_val, map_one, mul_one]
      map_comp {x y z} f g := by
        ext a
        revert a
        show ∀ a : MuInf, a * valueAtInfinity (f ≫ g).1 =
          a * valueAtInfinity f.1 * valueAtInfinity g.1
        intro a
        rw [ActionCategory.comp_val, map_mul, mul_comm (valueAtInfinity g.1), mul_assoc] }
  isTorsor _ := ⟨⟨(1 : MuInf)⟩, fun (x y : MuInf) => ⟨y * x⁻¹,
    by simp only [Action.ofMulAction_apply, smul_eq_mul, inv_mul_cancel_right]; rfl, fun a ha => by
    simp only [Action.ofMulAction_apply, smul_eq_mul] at ha
    rw [← ha, mul_inv_cancel_right]⟩⟩

end Torsor

end RT.Witnesses.RepresentationTheory.GeometricLanglands.HalfForm

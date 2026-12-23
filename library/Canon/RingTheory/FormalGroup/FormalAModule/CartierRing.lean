import Canon.RingTheory.FormalGroup.FormalAModule.CartierDieudonne
import Canon.RingTheory.LaurentSeries.Twisted
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section

open IsLocalRing MvPowerSeries InfiniteDimFormalAModule

universe u u' v w

/-- The pushforward `α_* : 𝒞(F; B) → 𝒞(G; B)` along a homomorphism `α : F → G`, as a homomorphism
of the curve groups: `α_*(γ +_F δ) = α_*γ +_G α_*δ` since `α(F(X, Y)) = G(α(X), α(Y))`; it makes
the sum of `Cart_A(B)` natural.
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
def InfiniteDimFormalAModule.Hom.mapCurveAddHom {A R I J B : Type*} [CommRing A] [CommRing R]
    [Algebra A R] [CommRing B] [Algebra R B] {M : InfiniteDimFormalAModule A R I}
    {N : InfiniteDimFormalAModule A R J} (α : Hom M N) : M.Curve B →+ N.Curve B := by
  refine AddMonoidHom.mk' α.mapCurve fun γ δ ↦ ?_
  have hX (k : Fin 2) : HasSubst fun i : I ↦ (X (k, i) : MvPowerSeries (Fin 2 × I) R) :=
    ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
      fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩
  have hsX (k : Fin 2) :
      HasSubst fun j ↦ (α.toFun j).subst fun i ↦ (X (k, i) : MvPowerSeries (Fin 2 × I) R) := by
    have hc := α.hasSubst.comp (hX k)
    simp only [substAlgHom_apply] at hc
    exact hc
  have hp : HasSubst fun p : Fin 2 × I ↦ ![γ.toFun, δ.toFun] p.1 p.2 := by
    have h : ∀ k, HasSubst (![γ.toFun, δ.toFun] k) := Fin.forall_fin_two.2 ⟨γ.hasSubst, δ.hasSubst⟩
    exact ⟨fun p ↦ (h p.1).const_coeff p.2, fun d ↦
      (Set.finite_iUnion fun k ↦ ((h k).coeff_zero d).image (Prod.mk k)).subset
        fun ⟨k, s⟩ hs ↦ Set.mem_iUnion.2 ⟨k, s, hs, rfl⟩⟩
  have hab : HasSubst fun p : Fin 2 × J ↦ ![fun j ↦ (α.toFun j).subst fun i ↦
      (X (0, i) : MvPowerSeries (Fin 2 × I) R), fun j ↦ (α.toFun j).subst fun i ↦
      (X (1, i) : MvPowerSeries (Fin 2 × I) R)] p.1 p.2 := by
    have h : ∀ k, HasSubst (![fun j ↦ (α.toFun j).subst fun i ↦
        (X (0, i) : MvPowerSeries (Fin 2 × I) R), fun j ↦ (α.toFun j).subst fun i ↦
        (X (1, i) : MvPowerSeries (Fin 2 × I) R)] k) := Fin.forall_fin_two.2 ⟨hsX 0, hsX 1⟩
    exact ⟨fun p ↦ (h p.1).const_coeff p.2, fun d ↦
      (Set.finite_iUnion fun k ↦ ((h k).coeff_zero d).image (Prod.mk k)).subset
        fun ⟨k, s⟩ hs ↦ Set.mem_iUnion.2 ⟨k, s, hs, rfl⟩⟩
  have hXp (k : Fin 2) (f : MvPowerSeries I R) :
      (map (algebraMap R B) (f.subst fun j ↦ (X (k, j) : MvPowerSeries (Fin 2 × I) R))).subst
          (fun p : Fin 2 × I ↦ ![γ.toFun, δ.toFun] p.1 p.2) =
        (map (algebraMap R B) f).subst (![γ.toFun, δ.toFun] k) := by
    rw [map_subst (hX k), subst_comp_subst_apply ((hX k).map _) hp]
    congr 1
    funext j
    rw [map_X, subst_X hp]
  refine Curve.ext (funext fun j ↦ ?_)
  change (map (algebraMap R B) (α.toFun j)).subst
      (fun i ↦ (map (algebraMap R B) (M.law i)).subst
        fun p : Fin 2 × I ↦ ![γ.toFun, δ.toFun] p.1 p.2) =
    (map (algebraMap R B) (N.law j)).subst fun p : Fin 2 × J ↦
      ![(α.mapCurve γ).toFun, (α.mapCurve δ).toFun] p.1 p.2
  rw [← subst_comp_subst_apply (M.hasSubst_law.map _) hp, ← map_subst M.hasSubst_law,
    congrFun α.map_add j, subst₂, map_subst hab, subst_comp_subst_apply (hab.map _) hp]
  congr 1
  funext ⟨k, l⟩
  fin_cases k
  · exact hXp 0 (α.toFun l)
  · exact hXp 1 (α.toFun l)

section CartierRing

variable (A : Type u) [CommRing A] [IsLocalRing A] (K : Type u') [Field K] [Algebra A K]
  (B : Type v) [CommRing B] [Algebra A B]

/-- `Cart_A(B)`: the operators of `𝒞_q(-; B)`, i.e. maps `Q : 𝒞_q(F; B) → 𝒞_q(F; B)` for every
formal `A`-module `F` over `B`, `q = #k` (`k` finite), with `Q(α_* γ) = α_*(Q γ)` for every
homomorphism `α : F → G` (whenever `α_* γ` is q-typical, which is always the case, a result).
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
@[ext]
structure FormalAModuleCat.CartierRing [IsDomain A] [IsFractionRing A K]
    [Finite (ResidueField A)] where
  /-- The component `Q : 𝒞_q(F; B) → 𝒞_q(F; B)`. -/
  app (M : FormalAModuleCat.{w} A B) : M.toModule.qTypicalCurves K B (Nat.card (ResidueField A)) →
    M.toModule.qTypicalCurves K B (Nat.card (ResidueField A))
  /-- `Q(α_* γ) = α_*(Q γ)`. -/
  naturality {M N : FormalAModuleCat.{w} A B} (α : Hom M.toModule N.toModule)
    (γ : M.toModule.qTypicalCurves K B (Nat.card (ResidueField A)))
    (h : α.mapCurve γ.1 ∈ N.toModule.qTypicalCurves K B (Nat.card (ResidueField A))) :
    (app N ⟨_, h⟩).1 = α.mapCurve (app M γ).1

namespace FormalAModuleCat.CartierRing

variable [IsDomain A] [IsFractionRing A K] [Finite (ResidueField A)]

/-- The product `PQ = P ∘ Q` and unit `1 = id` of `Cart_A(B)`.
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
instance : Monoid (CartierRing.{u, u', v, w} A K B) where
  mul P Q := ⟨fun M ↦ P.app M ∘ Q.app M, fun {M N} α γ h ↦ by
    have e : Q.app N ⟨_, h⟩ = ⟨_, Q.naturality α γ h ▸ (Q.app N ⟨_, h⟩).2⟩ :=
      Subtype.ext (Q.naturality α γ h)
    simp only [Function.comp_apply, e]
    exact P.naturality α _ _⟩
  one := ⟨fun _ ↦ id, fun _ _ _ ↦ rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- The zero `0γ = 0` of `Cart_A(B)` (`α(0) = 0` for every homomorphism `α`).
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
instance : Zero (CartierRing.{u, u', v, w} A K B) where
  zero := ⟨fun _ _ ↦ 0, fun α _ _ ↦ Curve.ext (funext fun j ↦ (subst_zero_of_constantCoeff_zero
    (by rw [constantCoeff_map, α.constantCoeff_toFun, map_zero])).symm)⟩

/-- The sum `(P + Q)γ = Pγ +_F Qγ` of `Cart_A(B)` (natural: `α_*` is additive).
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
instance : Add (CartierRing.{u, u', v, w} A K B) where
  add P Q := ⟨fun M γ ↦ P.app M γ + Q.app M γ, fun α γ h ↦ by
    rw [Submodule.coe_add, Submodule.coe_add, P.naturality, Q.naturality]
    exact (map_add α.mapCurveAddHom _ _).symm⟩

/-- The negative `(-P)γ = -(Pγ) = [-1]_F(Pγ)` of `Cart_A(B)` (natural: `α_*` is additive).
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
instance : Neg (CartierRing.{u, u', v, w} A K B) where
  neg P := ⟨fun M γ ↦ -P.app M γ, fun α γ h ↦ by
    rw [Submodule.coe_neg, Submodule.coe_neg, P.naturality]
    exact (map_neg α.mapCurveAddHom _).symm⟩

/-- The difference `(P - Q)γ = Pγ -_F Qγ` of `Cart_A(B)` (natural: `α_*` is additive).
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
instance : Sub (CartierRing.{u, u', v, w} A K B) where
  sub P Q := ⟨fun M γ ↦ P.app M γ - Q.app M γ, fun α γ h ↦ by
    rw [Submodule.coe_sub, Submodule.coe_sub, P.naturality, Q.naturality]
    exact (map_sub α.mapCurveAddHom _ _).symm⟩

/-- The multiples `(n • P)γ = n • Pγ`, `n ∈ ℕ`, in `Cart_A(B)` (natural: `α_*` is additive).
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
instance : SMul ℕ (CartierRing.{u, u', v, w} A K B) where
  smul n P := ⟨fun M γ ↦ n • P.app M γ, fun α γ h ↦ by
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, P.naturality]
    exact (map_nsmul α.mapCurveAddHom _ _).symm⟩

/-- The multiples `(n • P)γ = n • Pγ`, `n ∈ ℤ`, in `Cart_A(B)` (natural: `α_*` is additive).
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
instance : SMul ℤ (CartierRing.{u, u', v, w} A K B) where
  smul n P := ⟨fun M γ ↦ n • P.app M γ, fun α γ h ↦ by
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, P.naturality]
    exact (map_zsmul α.mapCurveAddHom _ _).symm⟩

/-- The additive group of `Cart_A(B)`: the group laws hold pointwise in each `𝒞_q(F; B)`. The left
distributive law `P(Q + R) = PQ + PR`, hence the ring `Cart_A(B)`, needs the additivity of
operators (29.3.2(ii)), a result.
See more: Hazewinkel, Formal Groups and Applications, (26.3.1).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
instance : AddCommGroup (CartierRing.{u, u', v, w} A K B) :=
  Function.Injective.addCommGroup (fun P ↦ P.app) (fun _ _ h ↦ CartierRing.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable {A K B} in
/-- The operator `[a]`, `γ ↦ [a]_F(γ)`, through which `A` acts on `𝒞_q(F; B)`: the composite of
`A → W^A_{q,∞}(B)`, `a ↦ ρ(a)`, with `W^A_{q,∞}(B) ↪ Cart_A(B)`, `b ↦ Σ V_qⁿ⟨bₙ⟩f_qⁿ`.
See more: Hazewinkel, Formal Groups and Applications, (26.3.2) The A-module structure.
Catalogue: ht-con-recovering-the-a-module-structure-on-q-f-b-from-the-embeddin. -/
def scalar (a : A) : CartierRing.{u, u', v, w} A K B where
  app _ γ := a • γ
  naturality {M N} α γ h := Curve.ext <| funext fun j ↦ by
    have hγ := γ.1.hasSubst
    have hα := α.hasSubst.map (algebraMap B B)
    have hs := (M.toModule.hasSubst_smul a).map (algebraMap B B)
    change (map (algebraMap B B) (N.toModule.smul a j)).subst
        (fun i ↦ (map (algebraMap B B) (α.toFun i)).subst γ.1.toFun) =
      (map (algebraMap B B) (α.toFun j)).subst
        (fun i ↦ (map (algebraMap B B) (M.toModule.smul a i)).subst γ.1.toFun)
    rw [← subst_comp_subst_apply hα hγ, ← subst_comp_subst_apply hs hγ,
      ← map_subst α.hasSubst, ← map_subst (M.toModule.hasSubst_smul a)]
    exact congrArg (fun f ↦ (map (algebraMap B B) f).subst γ.1.toFun)
      (congrFun (α.map_smul a) j).symm

end FormalAModuleCat.CartierRing

end CartierRing

variable {A : Type u} [CommRing A]

/-- `(ρ₀(a), ρ₁(a), …)`: the coordinates of the image of `a` under the structure map
`A → W^A_{q,∞}(B)`; since the ghost maps are `A`-algebra maps, `w^A_n(ρ(a)) = a` for all `n`.
See more: Hazewinkel, Formal Groups and Applications, (26.3.2) The A-module structure.
Catalogue: ht-con-recovering-the-a-module-structure-on-q-f-b-from-the-embeddin. -/
def RamifiedWittVectorFunctor.scalarCoord {π : A} {q : ℕ}
    (W : RamifiedWittVectorFunctor.{u, v} A π q)
    (B : CommAlgCat.{v} A) (a : A) : ℕ → B :=
  W.coord B (algebraMap A (W.toFunctor.obj B) a)

/-- The operator `⟨b⟩γ(t) = γ(bt)` on curves of a formal `A`-module with a finite index set.
See more: Hazewinkel, Formal Groups and Applications, Definition (29.7.1).
Catalogue: ht-def-height-of-a-formal-group-a-height. -/
def InfiniteDimFormalAModule.Curve.homothety {R I B : Type*} [CommRing R] [Algebra A R] [Finite I]
    [CommRing B] [Algebra R B] {M : InfiniteDimFormalAModule A R I} (b : B) (γ : M.Curve B) :
    M.Curve B :=
  have h (i : I) : PowerSeries.constantCoeff (PowerSeries.rescale b (γ.toFun i)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_toFun]
  ⟨fun i ↦ PowerSeries.rescale b (γ.toFun i), h, hasSubst_of_constantCoeff_zero h⟩

/-- The `A`-height of a finite-dimensional formal `A`-module `F` over a perfect extension `k'` of
`k`, `A` a discrete valuation ring with finite residue field `k` and uniformizer `π` (`_hπ`):
`dim_{k'} 𝒞_q(F; k')/[π]𝒞_q(F; k')`, `k'` acting by the `⟨b⟩`, i.e. the least `h` such that
some `e₁, …, e_h ∈ 𝒞_q` give a basis (every `x ≡ Σ ⟨bᵢ⟩eᵢ`, and `Σ ⟨bᵢ⟩eᵢ ≡ 0` only for `b = 0`,
modulo `[π]𝒞_q`), and `∞` if there is no finite one.
See more: Hazewinkel, Formal Groups and Applications, Definition (29.7.1).
Catalogue: ht-def-height-of-a-formal-group-a-height. -/
def MvFormalAModule.aHeight [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)]
    (K : Type u') [Field K] [Algebra A K] [IsFractionRing A K] {k' : Type v} [Field k']
    [PerfectField k'] [Algebra A k'] [Algebra (ResidueField A) k']
    [IsScalarTower A (ResidueField A) k'] {π : A} (_hπ : Irreducible π) {m : ℕ}
    (F : MvFormalAModule A k' m) : ℕ∞ :=
  let C := F.toInfiniteDimFormalAModule.qTypicalCurves K k' (Nat.card (ResidueField A))
  sInf ((↑) '' {n : ℕ | ∃ e : Fin n → C,
    (∀ x : C, ∃ (b : Fin n → k') (y : C), x.1 - ∑ i, (e i).1.homothety (b i) = π • y.1) ∧
    ∀ b : Fin n → k', (∃ y : C, ∑ i, (e i).1.homothety (b i) = π • y.1) → b = 0})

namespace RamifiedWittVectorFunctor

variable [IsDomain A] [IsDiscreteValuationRing A] {π : A} {q : ℕ}
  (W : RamifiedWittVectorFunctor.{u, v} A π q) (k' : Type v) [Field k'] [Algebra A k']

/-- The localized Dieudonné algebra `D'_A(k')`, `k'` a perfect extension of `k`, for `W` with
parameters `π` a uniformizer (`_hπ`) and `q = #k` (`_hq`): the twisted Laurent series
`Σ_{n ≥ n₀} V_qⁿ xₙ`, `xₙ ∈ W^A_{q,∞}(k')`, with `x V_q = V_q Γ_π(x)`, i.e. `D_A(k')` with `V_q`
inverted; `Γ_π = f_π` is an automorphism (`hσ`).
See more: Hazewinkel, Formal Groups and Applications, (29.6.10).
Catalogue: ht-def-localized-dieudonn-algebra-d-a-k. -/
abbrev LocalizedDieudonneAlgebra [Finite (ResidueField A)] (_hπ : Irreducible π)
    (_hq : q = Nat.card (ResidueField A)) [PerfectField k'] [Algebra (ResidueField A) k']
    [IsScalarTower A (ResidueField A) k']
    (hσ : Function.Bijective (W.frobenius.app (CommAlgCat.of A k')).hom) :
    Type v :=
  TwistedLaurentSeries (W.toFunctor.obj (CommAlgCat.of A k'))
    (RingEquiv.ofBijective (W.frobenius.app (CommAlgCat.of A k')).hom hσ)

/-- The `A`-algebra `D'_A(k')`: `a ↦ ρ(a)`, `ρ(a)` the image of `a` in `W^A_{q,∞}(k')` as a
constant series, which is central since `Γ_π` is an `A`-algebra map and so fixes `ρ(a)`.
See more: Hazewinkel, Formal Groups and Applications, (29.6.10).
Catalogue: ht-def-localized-dieudonn-algebra-d-a-k. -/
instance [Finite (ResidueField A)] {hπ : Irreducible π} {hq : q = Nat.card (ResidueField A)}
    [PerfectField k'] [Algebra (ResidueField A) k'] [IsScalarTower A (ResidueField A) k']
    {hσ : Function.Bijective (W.frobenius.app (CommAlgCat.of A k')).hom} :
    Algebra A (W.LocalizedDieudonneAlgebra k' hπ hq hσ) :=
  let Φ := RingEquiv.ofBijective (W.frobenius.app (CommAlgCat.of A k')).hom hσ
  have hΦ (a : A) : Φ ∈ MulAction.stabilizer (RingAut (W.toFunctor.obj (CommAlgCat.of A k')))
      (algebraMap A (W.toFunctor.obj (CommAlgCat.of A k')) a) :=
    (W.frobenius.app (CommAlgCat.of A k')).hom.commutes a
  RingHom.toAlgebra' (TwistedLaurentSeries.C.comp (algebraMap A _)) fun a η ↦ Subtype.ext <|
    HahnSeries.ext <| funext fun n ↦ LinearMap.ext fun x ↦ by
      obtain ⟨c, hc⟩ := η.2 n
      have hfix : (Φ ^ (-n)) (algebraMap A (W.toFunctor.obj (CommAlgCat.of A k')) a) =
          algebraMap A _ a :=
        MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (hΦ a) _)
      let H := HahnSeries ℤ (Module.End ℤ (W.toFunctor.obj (CommAlgCat.of A k')))
      let ρa : H := HahnSeries.single 0 (LinearMap.mulLeft ℤ (algebraMap A _ a))
      change (ρa * (η : H)).coeff n x = ((η : H) * ρa).coeff n x
      rw [HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_mul_single_zero, Module.End.mul_apply,
        Module.End.mul_apply, hc, hc, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
        mul_left_comm c, map_mul (Φ ^ (-n)) (algebraMap A _ a) (c * x), hfix]

/-- The Dieudonné algebra `D_A(k')`: the expressions `x₀ + Σ_{i ≥ 1} V_qⁱxᵢ + Σ_{i ≤ N} yᵢf_qⁱ`
(`xᵢ, yᵢ ∈ W^A_{q,∞}(k')`, finitely many `yᵢ`), with `f_qx = Γ_π(x)f_q`, `xV_q = V_qΓ_π(x)`,
`f_qV_q = π = V_qf_q`; inside `D'_A(k')` (`f_q = V_q⁻¹π`) the sub-`A`-algebra of the `Σ V_qⁿxₙ`
with `π^{-n} ∣ x_n` for `n < 0` (closed under products since `Γ_π(π) = π`).
See more: Hazewinkel, Formal Groups and Applications, (29.6.10).
Catalogue: ht-def-dieudonn-algebra-dieudonn-ring. -/
def dieudonneAlgebra [Finite (ResidueField A)] (hπ : Irreducible π)
    (hq : q = Nat.card (ResidueField A)) [PerfectField k'] [Algebra (ResidueField A) k']
    [IsScalarTower A (ResidueField A) k']
    (hσ : Function.Bijective (W.frobenius.app (CommAlgCat.of A k')).hom) :
    Subalgebra A (W.LocalizedDieudonneAlgebra k' hπ hq hσ) :=
  let p := algebraMap A (W.toFunctor.obj (CommAlgCat.of A k')) π
  let Φ := RingEquiv.ofBijective (W.frobenius.app (CommAlgCat.of A k')).hom hσ
  have hΦ : Φ ∈ MulAction.stabilizer (RingAut (W.toFunctor.obj (CommAlgCat.of A k'))) p :=
    (W.frobenius.app (CommAlgCat.of A k')).hom.commutes π
  have hc (η : W.LocalizedDieudonneAlgebra k' hπ hq hσ) (n : ℤ) (x) :
      (η : HahnSeries ℤ (Module.End ℤ _)).coeff n x =
        (Φ ^ (-n)) (TwistedLaurentSeries.coeff η n * x) := by
    obtain ⟨a, ha⟩ := η.2 n
    rw [TwistedLaurentSeries.coeff, ha, ha, mul_one, ← RingAut.mul_apply, ← zpow_add,
      add_neg_cancel, zpow_zero, RingAut.one_apply]
  { carrier := {η | ∀ n : ℤ, p ^ (-n).toNat ∣ TwistedLaurentSeries.coeff η n}
    mul_mem' := fun {η ζ} hη hζ n ↦ by
      simp only [TwistedLaurentSeries.coeff, Subring.coe_mul, HahnSeries.coeff_mul,
        LinearMap.sum_apply, map_sum]
      refine Finset.dvd_sum fun ij hij ↦ ?_
      obtain ⟨-, -, hn⟩ := Finset.mem_antidiagonal.1 hij
      rw [Module.End.mul_apply, hc, hc, mul_one, ← RingAut.mul_apply, ← zpow_add, ← hn,
        show ij.1 + ij.2 + -ij.1 = ij.2 by ring, map_mul, ← RingAut.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, RingAut.one_apply]
      have hfix : (Φ ^ ij.2) p = p := MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ hΦ _)
      refine (pow_dvd_pow p (show (-(ij.1 + ij.2)).toNat ≤ (-ij.1).toNat + (-ij.2).toNat by
        omega)).trans ?_
      rw [pow_add]
      refine mul_dvd_mul ?_ (hζ ij.2)
      obtain ⟨c, hc'⟩ := hη ij.1
      rw [hc', map_mul, map_pow, hfix]
      exact dvd_mul_right _ _
    one_mem' := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [neg_zero, Int.toNat_zero, pow_zero, one_dvd]
      · simp only [TwistedLaurentSeries.coeff, OneMemClass.coe_one, HahnSeries.coeff_one, hn,
          if_false, LinearMap.zero_apply, map_zero, dvd_zero]
    add_mem' := fun {η ζ} hη hζ n ↦ by
      simp only [TwistedLaurentSeries.coeff, Subring.coe_add,
        HahnSeries.coeff_add, LinearMap.add_apply, map_add] at hη hζ ⊢
      exact dvd_add (hη n) (hζ n)
    zero_mem' := fun n ↦ by
      simp only [TwistedLaurentSeries.coeff, ZeroMemClass.coe_zero, HahnSeries.coeff_zero,
        LinearMap.zero_apply, map_zero, dvd_zero]
    algebraMap_mem' := fun a n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [neg_zero, Int.toNat_zero, pow_zero]
        exact one_dvd _
      · change p ^ _ ∣ (Φ ^ n) ((HahnSeries.single 0 (LinearMap.mulLeft ℤ (algebraMap A _ a)) :
          HahnSeries ℤ (Module.End ℤ _)).coeff n 1)
        rw [HahnSeries.coeff_single_of_ne hn, LinearMap.zero_apply, map_zero]
        exact dvd_zero _ }

end RamifiedWittVectorFunctor

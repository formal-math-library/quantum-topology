import Canon.RingTheory.FormalGroup.Cartier.Ring
import Canon.RingTheory.FormalGroup.Cartier.Curves.Sanity

noncomputable section

open CategoryTheory MvPowerSeries

universe u v

namespace InfiniteDimFormalGroup

/-- `Ĝ_a = X + Y` with index set `Unit` over `A`, as an object of `FGA`. -/
abbrev FGA.gaUnit (A : Type u) [CommRing A] : FGA.{u, 0} A where
  ι := Unit
  law := addLawOver A Unit

private theorem subst₂_gaUnit {A τ : Type*} [CommRing A] (a b : Unit → MvPowerSeries τ A) :
    subst₂ (fun i : Unit ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Unit) A)) a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Unit) A) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Unit) A) :
        MvPowerSeries (Fin 2 × Unit) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

private theorem zero_comp_mor {A I J K : Type*} [CommRing A] (β : Mor A I J) :
    (0 : Mor A J K).comp β = 0 :=
  Mor.ext (funext fun _ ↦ by
    change (0 : MvPowerSeries J A).subst β.toFun = 0
    rw [← coe_substAlgHom β.hasSubst, map_zero])

private theorem comp_zero_mor {A I J K : Type*} [CommRing A] (α : Mor A J K) :
    α.comp (0 : Mor A I J) = 0 :=
  Mor.ext (funext fun k ↦ subst_zero_of_constantCoeff_zero (α.constantCoeff_eq_zero k))

/-- The zero homomorphism `F → F`, `α(X) = 0` (a helper term). -/
private def zeroHom {A : Type u} [CommRing A] (F : FGA.{u, v} A) : F ⟶ F where
  toMor := 0
  map_add := by
    rw [zero_comp_mor, zero_comp_mor, zero_comp_mor]
    have h : ((0 : Mor A (Fin 2 × F.ι) F.ι).pair 0) = 0 :=
      Mor.ext (funext fun | (0, _) => rfl | (1, _) => rfl)
    rw [h, comp_zero_mor]

private theorem cartierRing_ext {A : Type u} [CommRing A] {P Q : FGA.CartierRing.{u, v} A}
    (h : ∀ (F : FGA.{u, v} A) (γ : F.law.Curve) (i : F.ι),
      Mor.toFun (NatTrans.app P F γ) i = Mor.toFun (NatTrans.app Q F γ) i) : P = Q := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  ext γ : 3
  exact Mor.ext (funext (h F γ))

/-- `γ(tⁿ)` has no terms of degree `< n` when `γ(0) = 0`. -/
private theorem coeff_subst_X_pow_eq_zero {A : Type u} [CommRing A] (f : MvPowerSeries Unit A)
    (hf : f.constantCoeff = 0) {n : ℕ} (hn : n ≠ 0) (d : Unit →₀ ℕ) (hd : d.degree < n) :
    coeff d (f.subst fun _ : Unit ↦ (X () : MvPowerSeries Unit A) ^ n) = 0 := by
  apply coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (le_order_subst (HasSubst.X_pow hn) f)
  calc (d.degree : ℕ∞) < n := by exact_mod_cast hd
    _ = (n : ℕ∞) * 1 := (mul_one _).symm
    _ ≤ (⨅ _ : Unit, ((X () : MvPowerSeries Unit A) ^ n).order) * f.order :=
      mul_le_mul' (le_iInf fun _ ↦ le_order_pow_of_constantCoeff_eq_zero n (constantCoeff_X ()))
        (one_le_order_iff_constCoeff_eq_zero.2 hf)

/-- Convergence to `0` in `Mor(1, I)` from the eventual vanishing of each coefficient. -/
private theorem mor_tendsto_zero {A I ι : Type*} [CommRing A] {l : Filter ι}
    (u : ι → Mor A Unit I) (h : ∀ d : Unit →₀ ℕ, ∀ᶠ x in l, ∀ j, coeff d ((u x).toFun j) = 0) :
    Filter.Tendsto u l (nhds 0) := by
  let : TopologicalSpace (I → A) := ⊥
  have : DiscreteTopology (I → A) := ⟨rfl⟩
  change Filter.Tendsto _ _ (@nhds _ (⨅ d : Unit →₀ ℕ, TopologicalSpace.induced
    (fun α : Mor A Unit I ↦ fun j ↦ coeff d (α.toFun j)) ⊥) _)
  rw [nhds_iInf]
  refine Filter.tendsto_iInf.2 fun d ↦ ?_
  rw [nhds_induced, nhds_discrete, Filter.tendsto_comap_iff, Filter.tendsto_pure]
  exact (h d).mono fun x hx ↦ funext fun j ↦ (hx j).trans (map_zero (coeff d)).symm

namespace FGA

/-- Every operator fixes the zero curve: `0 = α_*(0)` for the zero homomorphism `α`, so
`Q(0) = Q(α_* 0) = α_*(Q 0) = 0` by naturality.
Catalogue: ht-def-operator-on-the-functor-of-curves. -/
theorem CurveOperator.app_zero {A : Type u} [CommRing A] (Q : CurveOperator.{u, v} A)
    (F : FGA.{u, v} A) : Mor.toFun (NatTrans.app Q F (0 : F.law.Curve)) = 0 := by
  have h := ConcreteCategory.congr_hom (NatTrans.naturality Q (zeroHom F)) (0 : F.law.Curve)
  have h2 : NatTrans.app Q F ((curveFunctor.{u, v} (A := A)).map (zeroHom F) (0 : F.law.Curve)) =
      NatTrans.app Q F (0 : F.law.Curve) :=
    congrArg (fun x ↦ NatTrans.app Q F x) (zero_comp_mor (0 : Mor A Unit F.ι))
  exact (congrArg Mor.toFun (h2.symm.trans h)).trans
    (congrArg Mor.toFun (zero_comp_mor (K := F.ι) (NatTrans.app Q F (0 : F.law.Curve))))

/-- Every operator commutes with the endomorphism `[a](X) = aX` of `Ĝ_a`:
`Q(aγ) = a Q(γ)` componentwise.
Catalogue: ht-def-operator-on-the-functor-of-curves. -/
theorem CurveOperator.app_smul_gaUnit {A : Type u} [CommRing A] (Q : CurveOperator.{u, 0} A)
    (a : A) (γ : (addLawOver A Unit).Curve) :
    Mor.toFun (NatTrans.app Q (gaUnit A) ((SMulEnd.smulAdd Unit a).curveMap γ)) () =
      C a * Mor.toFun (NatTrans.app Q (gaUnit A) γ) () := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.naturality Q (show gaUnit A ⟶ gaUnit A from Hom.smulAdd Unit a)) γ
  exact (congrArg (fun x : Mor A Unit Unit ↦ Mor.toFun x ()) h).trans
    (SMulEnd.curveMap_smulAdd a (NatTrans.app Q (gaUnit A) γ) ())

/-- `⟨2⟩ = comp(2t)` sends the curve `t²` of `Ĝ_a` over `ℤ` to `(2t)² = 4t²`.
Catalogue: ht-def-composition-operator. -/
theorem homothetyOperator_two_curveSq :
    Mor.toFun (NatTrans.app (homothetyOperator.{0, 0} (2 : ℤ)) (gaUnit ℤ) curveSq) () =
      C 4 * X () ^ 2 :=
  Curve.homothety_two_sq

/-- Composition operators compose contravariantly: `comp(χ₁) comp(χ₂) = comp(χ₂ ∘ χ₁)`, since
`comp(χ₁)(comp(χ₂)γ)(t) = γ(χ₂(χ₁(t)))`.
Catalogue: ht-def-composition-operator. -/
theorem compOperator_mul {A : Type u} [CommRing A] (χ₁ χ₂ : Mor A Unit Unit) :
    (compOperator.{u, v} χ₁ : CartierRing.{u, v} A) * compOperator χ₂ =
      compOperator (χ₂.comp χ₁) :=
  cartierRing_ext fun _ _ _ ↦ subst_comp_subst_apply χ₂.hasSubst χ₁.hasSubst _

/-- `comp(0)` is the zero operator: `γ(0) = 0` for every curve.
Catalogue: ht-def-composition-operator. -/
theorem compOperator_zero {A : Type u} [CommRing A] :
    (compOperator.{u, v} (0 : Mor A Unit Unit) : CartierRing.{u, v} A) = 0 :=
  cartierRing_ext fun _ γ i ↦ subst_zero_of_constantCoeff_zero (Mor.constantCoeff_eq_zero γ i)

/-- The calculation rule `⟨1⟩ = V_1 = 1` of (27.2.11).
Catalogue: ht-def-composition-operator. -/
theorem verschiebungOperator_one_and_homothetyOperator_one {A : Type u} [CommRing A] :
    (verschiebungOperator.{u, v} 1 : CartierRing.{u, v} A) = 1 ∧
      (homothetyOperator.{u, v} (1 : A) : CartierRing.{u, v} A) = 1 := by
  constructor <;> refine cartierRing_ext fun F γ i ↦ ?_
  · change (Mor.toFun γ i).subst
      (fun _ : Unit ↦ (X () : MvPowerSeries Unit A) ^ ((1 : ℕ+) : ℕ)) = Mor.toFun γ i
    rw [show ((1 : ℕ+) : ℕ) = 1 from rfl]
    simp only [pow_one]
    exact congrFun subst_self _
  · change (Mor.toFun γ i).subst (fun _ : Unit ↦ C (1 : A) * X ()) = Mor.toFun γ i
    simp only [map_one, one_mul]
    exact congrFun subst_self _

/-- The calculation rule `⟨a⟩⟨b⟩ = ⟨ab⟩` of (27.2.11).
Catalogue: ht-con-cartier-ring. -/
theorem CartierRing.homothetyOperator_mul {A : Type u} [CommRing A] (a b : A) :
    (homothetyOperator.{u, v} a : CartierRing.{u, v} A) * homothetyOperator b =
      homothetyOperator (a * b) := by
  refine cartierRing_ext fun F γ i ↦ ?_
  have ha : HasSubst fun _ : Unit ↦ (C a * X () : MvPowerSeries Unit A) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  have hb : HasSubst fun _ : Unit ↦ (C b * X () : MvPowerSeries Unit A) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  change ((Mor.toFun γ i).subst fun _ : Unit ↦ C b * X ()).subst (fun _ : Unit ↦ C a * X ()) =
    (Mor.toFun γ i).subst fun _ : Unit ↦ C (a * b) * X ()
  rw [subst_comp_subst_apply hb ha]
  congr 1
  funext _
  rw [subst_mul ha, subst_C, subst_X ha, ← mul_assoc, ← map_mul, mul_comm b a]

/-- On `Ĝ_a` the sum of `Cart(A)` is the componentwise sum: `(P + Q)γ = Pγ + Qγ`.
Catalogue: ht-con-cartier-ring. -/
theorem CartierRing.add_app_gaUnit {A : Type u} [CommRing A] (P Q : CartierRing.{u, 0} A)
    (γ : (addLawOver A Unit).Curve) :
    Mor.toFun (NatTrans.app (P + Q) (gaUnit A) γ) () =
      Mor.toFun (NatTrans.app P (gaUnit A) γ) () + Mor.toFun (NatTrans.app Q (gaUnit A) γ) () := by
  change subst₂ (fun i : Unit ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Unit) A))
    (Mor.toFun (NatTrans.app P (gaUnit A) γ)) (Mor.toFun (NatTrans.app Q (gaUnit A) γ)) () = _
  rw [subst₂_gaUnit]
  rfl

/-- Non-instance: `a ↦ ⟨a⟩` is not additive, `⟨1⟩ + ⟨1⟩ ≠ ⟨2⟩` in `Cart(ℤ)` (on `t² ∈ 𝒞(Ĝ_a; ℤ)`
they give `2t²` and `4t²`).
Catalogue: ht-con-cartier-ring. -/
theorem CartierRing.homothetyOperator_one_add_one_ne :
    (homothetyOperator.{0, 0} (1 : ℤ) : CartierRing.{0, 0} ℤ) + homothetyOperator 1 ≠
      homothetyOperator 2 := by
  intro h
  have e0 := CartierRing.add_app_gaUnit (homothetyOperator.{0, 0} (1 : ℤ))
    (homothetyOperator 1) curveSq
  have e1 : Mor.toFun (NatTrans.app (homothetyOperator.{0, 0} (1 : ℤ)) (gaUnit ℤ) curveSq) () =
      X () ^ 2 :=
    congrArg (fun x : Mor ℤ Unit Unit ↦ Mor.toFun x ())
      (Curve.homothety_one (F := addLawOver ℤ Unit) curveSq)
  have h1 : (X () ^ 2 + X () ^ 2 : MvPowerSeries Unit ℤ) = C 4 * X () ^ 2 := by
    refine (congrArg₂ (· + ·) e1 e1).symm.trans (e0.symm.trans (Eq.trans ?_
      homothetyOperator_two_curveSq))
    exact congrArg (fun Q : CartierRing.{0, 0} ℤ ↦
      Mor.toFun (NatTrans.app Q (gaUnit ℤ) curveSq) ()) h
  have h2 := congrArg (coeff (Finsupp.single () 2)) h1
  have c2 : coeff (Finsupp.single () 2) (X () ^ 2 : MvPowerSeries Unit ℤ) = 1 := by
    rw [coeff_X_pow, if_pos rfl]
  rw [map_add, coeff_C_mul, c2] at h2
  norm_num at h2

/-- Degenerate case: `Cart(A)` is the zero ring exactly when `A` is (over `A = 0` every curve is
`0`; otherwise `0 ≠ 1` on the curve `t` of `Ĝ_a`).
Catalogue: ht-con-cartier-ring. -/
theorem CartierRing.subsingleton_iff {A : Type u} [CommRing A] :
    Subsingleton (CartierRing.{u, 0} A) ↔ Subsingleton A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun P Q ↦ cartierRing_ext fun F γ i ↦
    MvPowerSeries.ext fun d ↦ Subsingleton.elim _ _⟩⟩
  have e := congrArg (fun Q : CartierRing.{u, 0} A ↦ coeff (Finsupp.single () 1)
    (Mor.toFun (NatTrans.app Q (gaUnit A) (Curve.standard (addLawOver A Unit) ())) ()))
    (Subsingleton.elim (0 : CartierRing.{u, 0} A) 1)
  change coeff (Finsupp.single () 1) (0 : MvPowerSeries Unit A) =
    coeff (Finsupp.single () 1) (Mor.toFun (Curve.standard (addLawOver A Unit) ()) ()) at e
  exact subsingleton_of_zero_eq_one (by simpa [Curve.standard, coeff_X] using e)

/-- `𝔲_1 = Cart(A)` (the indexing starts at `m = 1`) and `V_n ∈ 𝔲_n`.
Catalogue: ht-con-cart-a-as-a-complete-topological-ring. -/
theorem CartierRing.filtration_one_and_verschiebungOperator_mem {A : Type u} [CommRing A] :
    CartierRing.filtration.{u, v} (A := A) 1 = Set.univ ∧
      ∀ n : ℕ+, (verschiebungOperator.{u, v} n : CartierRing.{u, v} A) ∈
        CartierRing.filtration (n : ℕ) := by
  refine ⟨Set.eq_univ_of_forall fun Q F γ ↦ ?_, fun n F γ i d hd ↦ ?_⟩
  · rw [(Curve.filtration_one_eq_univ_and_antitone F.law).1]
    exact Set.mem_univ _
  · exact (coeff_subst_X_pow_eq_zero _ (Mor.constantCoeff_eq_zero γ i) n.ne_zero d hd).trans
      (map_zero (coeff d)).symm

/-- Non-instance: over a nonzero ring `1 ∉ 𝔲_2` (the identity does not raise degrees).
Catalogue: ht-con-cart-a-as-a-complete-topological-ring. -/
theorem CartierRing.one_not_mem_filtration_two {A : Type u} [CommRing A] [Nontrivial A] :
    (1 : CartierRing.{u, 0} A) ∉ CartierRing.filtration 2 := fun h ↦
  (Curve.standard_mem_filtration (addLawOver A Unit) ()).2
    (h (gaUnit A) (Curve.standard (addLawOver A Unit) ()))

/-- `𝔲_n` is a right ideal for the product: `Q ∈ 𝔲_n` implies `QP ∈ 𝔲_n`.
Catalogue: ht-con-cart-a-as-a-complete-topological-ring. -/
theorem CartierRing.mul_mem_filtration {A : Type u} [CommRing A] {n : ℕ}
    {Q : CartierRing.{u, v} A} (hQ : Q ∈ CartierRing.filtration n) (P : CartierRing.{u, v} A) :
    Q * P ∈ CartierRing.filtration n :=
  fun F γ ↦ hQ F (NatTrans.app P F γ)

/-- `V_n → 0` in `Cart(A)`: the topology is not discrete, and `Σ V_n⟨a_n⟩` can converge.
Catalogue: ht-con-cart-a-as-a-complete-topological-ring. -/
theorem CartierRing.tendsto_verschiebungOperator {A : Type u} [CommRing A] :
    Filter.Tendsto (fun n : ℕ+ ↦ (verschiebungOperator.{u, v} n : CartierRing.{u, v} A))
      Filter.atTop (nhds 0) := by
  change Filter.Tendsto _ _ (@nhds _ (⨅ (F : FGA.{u, v} A) (γ : F.law.Curve),
    @TopologicalSpace.induced (CartierRing.{u, v} A) F.law.Curve (fun Q ↦ NatTrans.app Q F γ)
      inferInstance) 0)
  rw [nhds_iInf]
  refine Filter.tendsto_iInf.2 fun F ↦ ?_
  rw [nhds_iInf]
  refine Filter.tendsto_iInf.2 fun γ ↦ ?_
  refine Filter.Tendsto.mono_right (Filter.tendsto_comap_iff.2 ?_)
    (nhds_induced (α := F.law.Curve) (fun Q : CartierRing.{u, v} A ↦ NatTrans.app Q F γ) 0).ge
  exact mor_tendsto_zero (I := F.ι) _ fun d ↦ Filter.eventually_atTop.2
    ⟨⟨d.degree + 1, Nat.succ_pos _⟩, fun n hn j ↦ coeff_subst_X_pow_eq_zero _
      (Mor.constantCoeff_eq_zero γ j) n.ne_zero d (Nat.lt_of_succ_le hn)⟩

end FGA

end InfiniteDimFormalGroup

import Canon.RingTheory.FormalGroup.FormalAModule.Height
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

noncomputable section

namespace FormalAModule

variable {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]

/-- The endomorphism monoid of a formal `A`-module `N` over `B`: the product of `α` and `β` is the
composite `α(β(X))` (first `β`), the unit is `X`. It is the multiplicative monoid of the ring
`A-End_B(N)`.
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
instance Hom.instMonoid (N : FormalAModule A B) : Monoid (N.Hom N) where
  mul α β :=
    { toHom := FormalGroup.Hom.comp β.toHom α.toHom
      map_smul a := by
        have ha := PowerSeries.HasSubst.of_constantCoeff_zero' (N.constantCoeff_smul a)
        have hα := PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero
        have hβ := PowerSeries.HasSubst.of_constantCoeff_zero' β.constantCoeff_eq_zero
        change PowerSeries.subst (N.smul a) (PowerSeries.subst β.toPowerSeries α.toPowerSeries) =
          PowerSeries.subst (PowerSeries.subst β.toPowerSeries α.toPowerSeries) (N.smul a)
        rw [PowerSeries.subst_comp_subst_apply hβ ha, β.map_smul a,
          ← PowerSeries.subst_comp_subst_apply ha hβ, α.map_smul a,
          PowerSeries.subst_comp_subst_apply hα hβ] }
  one :=
    { toHom := FormalGroup.Hom.id _
      map_smul a := by
        change PowerSeries.X.subst (N.smul a) = (N.smul a).subst PowerSeries.X
        rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero'
          (N.constantCoeff_smul a)), PowerSeries.X_subst] }
  mul_assoc α β γ := Hom.ext (PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' β.constantCoeff_eq_zero)
    (PowerSeries.HasSubst.of_constantCoeff_zero' γ.constantCoeff_eq_zero) α.toPowerSeries)
  one_mul α := Hom.ext (PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero))
  mul_one α := Hom.ext (PowerSeries.X_subst α.toPowerSeries)

section NotationPlumbing

/-- `F(f, g)(a) = F(f(a), g(a))`: substituting into a two-variable series evaluated at a pair.
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
theorem subst_pair_subst {σ : Type*} (P : MvPowerSeries (Fin 2) B) {f g : PowerSeries B}
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0) {a : MvPowerSeries σ B}
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (P.subst ![f, g] : PowerSeries B) = P.subst ![f.subst a, g.subst a] := by
  have hfg : MvPowerSeries.HasSubst ![f, g] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> assumption
  rw [PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply hfg ha.const]
  congr 1
  funext i
  fin_cases i <;> rfl

end NotationPlumbing

/-- `[a]_F` as an endomorphism of the formal `A`-module `N` (`A` is commutative).
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
def smulHom (N : FormalAModule A B) (a : A) : N.Hom N where
  toPowerSeries := N.smul a
  constantCoeff_eq_zero := N.constantCoeff_smul a
  map_add := N.smul_map_add a
  map_smul b := by rw [← N.smul_mul, ← N.smul_mul, mul_comm]

/-- The zero of `A-End_B(N)`: the series `0`.
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
instance Hom.instZero (N : FormalAModule A B) : Zero (N.Hom N) where
  zero :=
    { toPowerSeries := 0
      constantCoeff_eq_zero := map_zero _
      map_add := by
        rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero
          N.law.toFormalGroup.zero_constantCoeff), map_zero]
        simp_rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X _), map_zero]
        exact (MvPowerSeries.subst_zero_of_constantCoeff_zero
          N.law.toFormalGroup.zero_constantCoeff).symm
      map_smul a := by
        rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero'
          (N.constantCoeff_smul a)), map_zero]
        exact (PowerSeries.subst_zero_of_constantCoeff_zero (N.constantCoeff_smul a)).symm }

/-- The sum in `A-End_B(N)`: `(α + β)(X) = F(α(X), β(X))`, `F` the law of `N`.
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
instance Hom.instAdd (N : FormalAModule A B) : Add (N.Hom N) where
  add α β :=
    { toPowerSeries := N.law.toFormalGroup.toPowerSeries.subst ![α.toPowerSeries, β.toPowerSeries]
      constantCoeff_eq_zero := MvPowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
          fin_cases i; exacts [α.constantCoeff_eq_zero, β.constantCoeff_eq_zero])
        (fun i ↦ by fin_cases i; exacts [α.constantCoeff_eq_zero, β.constantCoeff_eq_zero])
        N.law.toFormalGroup.zero_constantCoeff
      map_add := by
        set F := N.law.toFormalGroup
        have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
        have hs (γ : N.Hom N) (i : Fin 2) : PowerSeries.HasSubst
            (γ.toPowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) :=
          PowerSeries.HasSubst.of_constantCoeff_zero
            (PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
              γ.constantCoeff_eq_zero)
        have hpair (γ : N.Hom N) : (fun i ↦ γ.toPowerSeries.subst
            (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) =
            ![γ.toPowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) B),
              γ.toPowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) B)] := by
          funext i
          fin_cases i <;> rfl
        rw [subst_pair_subst _ α.constantCoeff_eq_zero β.constantCoeff_eq_zero hF, α.map_add,
          β.map_add, hpair α, hpair β]
        simp_rw [subst_pair_subst _ α.constantCoeff_eq_zero β.constantCoeff_eq_zero
          (PowerSeries.HasSubst.X _)]
        refine (congrArg Subtype.val (add_add_add_comm (G := F.Point (Fin 2))
          ⟨_, hs α 0⟩ ⟨_, hs α 1⟩ ⟨_, hs β 0⟩ ⟨_, hs β 1⟩)).trans
          (congrArg (MvPowerSeries.subst · F.toPowerSeries) ?_)
        funext i
        fin_cases i <;> rfl
      map_smul a := by
        set F := N.law.toFormalGroup
        have ha := PowerSeries.HasSubst.of_constantCoeff_zero' (N.constantCoeff_smul a)
        have hlaw : (N.smul a).subst (F.toPowerSeries.subst ![α.toPowerSeries, β.toPowerSeries]) =
            F.toPowerSeries.subst
              ![(N.smul a).subst α.toPowerSeries, (N.smul a).subst β.toPowerSeries] := by
          have hfg : MvPowerSeries.HasSubst ![α.toPowerSeries, β.toPowerSeries] :=
            MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
              fin_cases i; exacts [α.constantCoeff_eq_zero, β.constantCoeff_eq_zero]
          have hX : MvPowerSeries.HasSubst
              fun i ↦ (N.smul a).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) :=
            MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
              PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
                (N.constantCoeff_smul a)
          calc (N.smul a).subst (F.toPowerSeries.subst ![α.toPowerSeries, β.toPowerSeries])
              = MvPowerSeries.subst ![α.toPowerSeries, β.toPowerSeries]
                  ((N.smul a).subst F.toPowerSeries) :=
                (MvPowerSeries.subst_comp_subst_apply
                  (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff).const hfg
                  _).symm
            _ = F.toPowerSeries.subst fun i ↦ MvPowerSeries.subst
                  ![α.toPowerSeries, β.toPowerSeries]
                  ((N.smul a).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) := by
                rw [N.smul_map_add a, MvPowerSeries.subst_comp_subst_apply hX hfg]
            _ = _ := by
                congr 1
                funext i
                rw [PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply
                  (PowerSeries.HasSubst.X i).const hfg, MvPowerSeries.subst_X hfg]
                fin_cases i <;> rfl
        rw [subst_pair_subst _ α.constantCoeff_eq_zero β.constantCoeff_eq_zero ha, α.map_smul,
          β.map_smul, hlaw] }

/-- The negative in `A-End_B(N)`: `(-α)(X) = [-1]_F(α(X))`, the composite `[-1]_F * α`; this is
`ι_F(α(X))`, the formal inverse `ι_F` of the law being `[-1]_F`.
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
instance Hom.instNeg (N : FormalAModule A B) : Neg (N.Hom N) where
  neg α := smulHom N (-1) * α

/-- The ring `A-End_B(N)`: sum `F(α(X), β(X))`, zero `0`, negative `[-1]_F(α(X)) = ι_F(α(X))`; its
multiplicative monoid is `Hom.instMonoid` (`α * β = α(β(X))`, unit `X`).
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
instance Hom.instRing (N : FormalAModule A B) : Ring (N.Hom N) where
  __ := Hom.instMonoid N
  add_assoc α β γ := Hom.ext (N.law.toFormalGroup.assoc'
    (PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero)
    (PowerSeries.HasSubst.of_constantCoeff_zero' β.constantCoeff_eq_zero)
    (PowerSeries.HasSubst.of_constantCoeff_zero' γ.constantCoeff_eq_zero))
  zero_add α := Hom.ext (FormalGroup.zero_add _
    (PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero))
  add_zero α := Hom.ext (FormalGroup.add_zero _
    (PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero))
  add_comm α β := Hom.ext (N.law.toFormalGroup.comm'
    (PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero)
    (PowerSeries.HasSubst.of_constantCoeff_zero' β.constantCoeff_eq_zero))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel α := by
    have hα := PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero
    have h0 : N.smul 0 = 0 := by
      set e := N.smul 0 with he_def
      have hc : e.constantCoeff = 0 := N.constantCoeff_smul 0
      have hd : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero' hc
      have hee : e.subst e = e := by rw [he_def, ← N.smul_mul, mul_zero]
      have key : ∀ n, PowerSeries.X ^ (n + 2) ∣ e := by
        intro n
        induction n with
        | zero =>
          refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
          interval_cases m
          · exact (PowerSeries.coeff_zero_eq_constantCoeff_apply e).trans hc
          · rw [he_def, N.coeff_one_smul, map_zero]
        | succ n ih =>
          obtain ⟨g, hg⟩ := ih
          have h1 : e = e ^ (n + 2) * g.subst e :=
            calc e = e.subst e := hee.symm
              _ = (PowerSeries.X ^ (n + 2) * g).subst e := by rw [← hg]
              _ = _ := by
                rw [PowerSeries.subst_mul hd, PowerSeries.subst_pow hd, PowerSeries.subst_X hd]
          have h2 : PowerSeries.X ^ ((n + 2) * (n + 2)) ∣ e := by
            rw [h1, pow_mul]
            exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd ⟨g, hg⟩ _) _
          exact (pow_dvd_pow _ (by nlinarith)).trans h2
      ext m
      rw [map_zero]
      exact PowerSeries.X_pow_dvd_iff.1 (key m) m (by omega)
    apply Hom.ext
    change N.law.toFormalGroup.toPowerSeries.subst
      ![(N.smul (-1)).subst α.toPowerSeries, α.toPowerSeries] = 0
    calc N.law.toFormalGroup.toPowerSeries.subst
          ![(N.smul (-1)).subst α.toPowerSeries, α.toPowerSeries]
        = N.law.toFormalGroup.toPowerSeries.subst
          ![(N.smul (-1)).subst α.toPowerSeries, PowerSeries.X.subst α.toPowerSeries] := by
          rw [PowerSeries.subst_X hα]
      _ = PowerSeries.subst α.toPowerSeries (N.law.toFormalGroup.toPowerSeries.subst
          ![N.smul (-1), PowerSeries.X] : PowerSeries B) :=
          (subst_pair_subst _ (N.constantCoeff_smul _) PowerSeries.constantCoeff_X hα).symm
      _ = PowerSeries.subst α.toPowerSeries (N.smul 0) := by
          rw [← N.smul_one, ← N.smul_add, neg_add_cancel]
      _ = 0 := by
          rw [h0, ← PowerSeries.coe_substAlgHom hα, map_zero]
  left_distrib α β γ := Hom.ext (by
    set F := N.law.toFormalGroup
    have hβγ : MvPowerSeries.HasSubst ![β.toPowerSeries, γ.toPowerSeries] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i; exacts [β.constantCoeff_eq_zero, γ.constantCoeff_eq_zero]
    have hX : MvPowerSeries.HasSubst
        fun i ↦ α.toPowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          α.constantCoeff_eq_zero
    change α.toPowerSeries.subst (F.toPowerSeries.subst ![β.toPowerSeries, γ.toPowerSeries]) =
      F.toPowerSeries.subst
        ![α.toPowerSeries.subst β.toPowerSeries, α.toPowerSeries.subst γ.toPowerSeries]
    calc α.toPowerSeries.subst (F.toPowerSeries.subst ![β.toPowerSeries, γ.toPowerSeries])
        = MvPowerSeries.subst ![β.toPowerSeries, γ.toPowerSeries]
            (α.toPowerSeries.subst F.toPowerSeries) :=
          (MvPowerSeries.subst_comp_subst_apply
            (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff).const hβγ _).symm
      _ = F.toPowerSeries.subst fun i ↦ MvPowerSeries.subst ![β.toPowerSeries, γ.toPowerSeries]
            (α.toPowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) := by
          rw [α.map_add, MvPowerSeries.subst_comp_subst_apply hX hβγ]
      _ = _ := by
          congr 1
          funext i
          rw [PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply
            (PowerSeries.HasSubst.X i).const hβγ, MvPowerSeries.subst_X hβγ]
          fin_cases i <;> rfl)
  right_distrib α β γ := Hom.ext (subst_pair_subst _ α.constantCoeff_eq_zero
    β.constantCoeff_eq_zero (PowerSeries.HasSubst.of_constantCoeff_zero' γ.constantCoeff_eq_zero))
  zero_mul α := Hom.ext (by
    change PowerSeries.subst α.toPowerSeries (0 : PowerSeries B) = 0
    rw [← PowerSeries.coe_substAlgHom
      (PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero), map_zero])
  mul_zero α := Hom.ext (PowerSeries.subst_zero_of_constantCoeff_zero α.constantCoeff_eq_zero)

/-- `ρ_F : A → A-End_B(N)`, `a ↦ [a]_F`, as a ring homomorphism.
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
def smulRingHom (N : FormalAModule A B) : A →+* N.Hom N where
  toFun := N.smulHom
  map_one' := Hom.ext N.smul_one
  map_mul' a b := Hom.ext (N.smul_mul a b)
  map_zero' := by
    have h : N.smulHom 0 + N.smulHom 0 = N.smulHom 0 := Hom.ext (by
      change N.law.toFormalGroup.toPowerSeries.subst ![N.smul 0, N.smul 0] = N.smul 0
      rw [← N.smul_add, add_zero])
    exact add_eq_right.1 h
  map_add' a b := Hom.ext (N.smul_add a b)

/-- `A-End_C(F)` for a formal `A`-module `M` (law `F(X, Y)`) over `B` and a `B`-algebra `C`: the
`A`-module endomorphisms over `C` of the base change `φ_* F` along the structure map `φ : B → C`,
i.e. the `α(X) ∈ C[[X]]` with `α(0) = 0`, `α(F^φ(X, Y)) = F^φ(α(X), α(Y))` and
`α([a]_{F^φ}(X)) = [a]_{F^φ}(α(X))` for all `a ∈ A`; a ring under `F^φ(α(X), β(X))` and
`α(β(X))` (`Hom.instRing`). For `C = 0` it is a single point.
See more: Hazewinkel, Formal Groups and Applications, Notation (23.1.5).
Catalogue: ht-not-a-end-c-f-x-y. -/
abbrev End (M : FormalAModule A B) (C : Type*) [CommRing C] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] : Type _ :=
  (M.map (IsScalarTower.toAlgHom A B C)).Hom (M.map (IsScalarTower.toAlgHom A B C))

/-- The base change `A-End_C(F) → A-End_{C'}(F)` along a `B`-algebra map `ψ : C → C'`:
`α(X) ↦ α^ψ(X)`, `ψ` applied to the coefficients; a ring homomorphism. The reduction
`A-End_{A(L)}(F) → A-End_{k^a}(F)` of (23.1.7) is a case.
See more: Hazewinkel, Formal Groups and Applications, (21.8.18).
See more: Hazewinkel, Formal Groups and Applications, (23.1.7).
Catalogue: ht-not-a-end-c-f-x-y. -/
def End.map (M : FormalAModule A B) {C C' : Type*} [CommRing C] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] [CommRing C'] [Algebra A C'] [Algebra B C'] [IsScalarTower A B C']
    (ψ : C →ₐ[B] C') : M.End C →+* M.End C' :=
  have hψ : (ψ : C →+* C').comp (algebraMap B C) = algebraMap B C' :=
    RingHom.ext fun b ↦ ψ.commutes b
  have hF : MvPowerSeries.map (ψ : C →+* C')
      (MvPowerSeries.map (algebraMap B C) M.law.toFormalGroup.toPowerSeries) =
      MvPowerSeries.map (algebraMap B C') M.law.toFormalGroup.toPowerSeries := by
    rw [MvPowerSeries.map_map, hψ]
  have hS (a : A) : PowerSeries.map (ψ : C →+* C') (PowerSeries.map (algebraMap B C) (M.smul a)) =
      PowerSeries.map (algebraMap B C') (M.smul a) := by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp, hψ]
  have hFc : PowerSeries.HasSubst
      (MvPowerSeries.map (algebraMap B C) M.law.toFormalGroup.toPowerSeries) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (M.map (IsScalarTower.toAlgHom A B C)).law.toFormalGroup.zero_constantCoeff
  { toFun α :=
      { toPowerSeries := PowerSeries.map (ψ : C →+* C') α.toPowerSeries
        constantCoeff_eq_zero := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, α.constantCoeff_eq_zero, map_zero]
        map_add := by
          have hX : MvPowerSeries.HasSubst
              fun i ↦ PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) C)
                α.toPowerSeries :=
            MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
              PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
                α.constantCoeff_eq_zero
          have h : PowerSeries.subst
              (MvPowerSeries.map (algebraMap B C) M.law.toFormalGroup.toPowerSeries)
                α.toPowerSeries =
              MvPowerSeries.subst (fun i ↦ PowerSeries.subst
                (MvPowerSeries.X i : MvPowerSeries (Fin 2) C) α.toPowerSeries)
                (MvPowerSeries.map (algebraMap B C) M.law.toFormalGroup.toPowerSeries) :=
            α.map_add
          change PowerSeries.subst
              (MvPowerSeries.map (algebraMap B C') M.law.toFormalGroup.toPowerSeries)
                (PowerSeries.map (ψ : C →+* C') α.toPowerSeries) =
              MvPowerSeries.subst (fun i ↦ PowerSeries.subst
                (MvPowerSeries.X i : MvPowerSeries (Fin 2) C')
                  (PowerSeries.map (ψ : C →+* C') α.toPowerSeries))
                (MvPowerSeries.map (algebraMap B C') M.law.toFormalGroup.toPowerSeries)
          rw [← hF, ← PowerSeries.map_subst hFc, h, MvPowerSeries.map_subst hX]
          congr 1
          funext i
          rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), MvPowerSeries.map_X]
        map_smul a := by
          have hsa : PowerSeries.HasSubst (PowerSeries.map (algebraMap B C) (M.smul a)) :=
            PowerSeries.HasSubst.of_constantCoeff_zero'
              ((M.map (IsScalarTower.toAlgHom A B C)).constantCoeff_smul a)
          have hα := PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero
          change PowerSeries.subst (PowerSeries.map (algebraMap B C') (M.smul a))
              (PowerSeries.map (ψ : C →+* C') α.toPowerSeries) =
            PowerSeries.subst (PowerSeries.map (ψ : C →+* C') α.toPowerSeries)
              (PowerSeries.map (algebraMap B C') (M.smul a))
          rw [← hS a]
          exact (PowerSeries.map_subst hsa (h := (ψ : C →+* C')) α.toPowerSeries).symm.trans
            ((congrArg (MvPowerSeries.map (ψ : C →+* C')) (α.map_smul a)).trans
              (PowerSeries.map_subst hα (h := (ψ : C →+* C')) _)) }
    map_one' := Hom.ext (PowerSeries.map_X (ψ : C →+* C'))
    map_mul' α β := Hom.ext (PowerSeries.map_subst
      (PowerSeries.HasSubst.of_constantCoeff_zero' β.constantCoeff_eq_zero) α.toPowerSeries)
    map_zero' := Hom.ext (map_zero (PowerSeries.map (ψ : C →+* C')))
    map_add' α β := Hom.ext (by
      have hαβ : MvPowerSeries.HasSubst ![α.toPowerSeries, β.toPowerSeries] :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
          fin_cases i; exacts [α.constantCoeff_eq_zero, β.constantCoeff_eq_zero]
      change MvPowerSeries.map (ψ : C →+* C') (MvPowerSeries.subst
          ![α.toPowerSeries, β.toPowerSeries]
          (MvPowerSeries.map (algebraMap B C) M.law.toFormalGroup.toPowerSeries)) =
        MvPowerSeries.subst ![PowerSeries.map (ψ : C →+* C') α.toPowerSeries,
          PowerSeries.map (ψ : C →+* C') β.toPowerSeries]
          (MvPowerSeries.map (algebraMap B C') M.law.toFormalGroup.toPowerSeries)
      rw [MvPowerSeries.map_subst hαβ, hF]
      congr 1
      funext i
      fin_cases i <;> rfl) }

variable (A) in
/-- A formal `A'`-module `M` over `B` regarded as a formal `A`-module along `A → A'` (for
`A ⊂ A'` rings of integers of `K ⊂ L`): the same law, with `[a]_M` for `a ∈ A`.
See more: Hazewinkel, Formal Groups and Applications, (23.1.7).
Catalogue: ht-con-lubin-tate-formal-group-law-2. -/
def restrictScalars {A' : Type*} [CommRing A'] [Algebra A A'] [Algebra A' B]
    [IsScalarTower A A' B] (M : FormalAModule A' B) : FormalAModule A B where
  law := M.law
  smul a := M.smul (algebraMap A A' a)
  constantCoeff_smul a := M.constantCoeff_smul _
  smul_map_add a := M.smul_map_add _
  smul_add a b := by
    rw [map_add, M.smul_add]
  smul_mul a b := by
    rw [map_mul, M.smul_mul]
  smul_one := by
    rw [map_one, M.smul_one]
  coeff_one_smul a := by
    rw [M.coeff_one_smul]
    exact (IsScalarTower.algebraMap_apply A A' B a).symm

section LubinTate

variable (O : Type*) [CommRing O] [IsDomain O] [IsLocalRing O] (L : Type*) [Field L]
  [Algebra O L] [IsFractionRing O L]

/-- The Lubin–Tate formal `A(L)`-module `F(X, Y)` over `O = A(L)` of (23.1.7): the formal
`O`-module with `O`-logarithm `f(X) = X + π_L⁻¹ f(X^{q'}) = Σ_{i ≥ 0} π_L⁻ⁱ X^{q'^i}` over
`L = Frac O`, `q' = #(O/𝔪_O)`; this is `F_1^O`, of `O`-height `1` (it exists by the
functional-equation lemma, and this chooses it).
See more: Hazewinkel, Formal Groups and Applications, (23.1.7).
Catalogue: ht-con-lubin-tate-formal-group-law-2. -/
def lubinTate (πL : O) : FormalAModule O O :=
  standard O L πL 1

/-- `a ↦ [a]_F` from `A(L)` into `A(K)-End_{A(L)}(F)`, `F = lubinTate O L π_L` regarded as a
formal `A(K)`-module: `[a]_F` commutes with every `[b]_F`, `b ∈ A(K)`, as `O` is commutative.
See more: Hazewinkel, Formal Groups and Applications, (23.1.7).
Catalogue: ht-con-lubin-tate-formal-group-law-2. -/
def lubinTateEmbedding (AK : Type*) [CommRing AK] [Algebra AK O] (πL a : O) :
    (restrictScalars AK (lubinTate O L πL)).End O where
  toPowerSeries := PowerSeries.map (algebraMap O O) ((lubinTate O L πL).smul a)
  constantCoeff_eq_zero :=
    ((lubinTate O L πL).map (IsScalarTower.toAlgHom O O O)).constantCoeff_smul a
  map_add := ((lubinTate O L πL).map (IsScalarTower.toAlgHom O O O)).smul_map_add a
  map_smul b := by
    change (((lubinTate O L πL).map (IsScalarTower.toAlgHom O O O)).smul a).subst
        (((lubinTate O L πL).map (IsScalarTower.toAlgHom O O O)).smul (algebraMap AK O b)) =
      (((lubinTate O L πL).map (IsScalarTower.toAlgHom O O O)).smul (algebraMap AK O b)).subst
        (((lubinTate O L πL).map (IsScalarTower.toAlgHom O O O)).smul a)
    rw [← FormalAModule.smul_mul, ← FormalAModule.smul_mul, mul_comm]

end LubinTate

end FormalAModule

section Unramified

variable (B : Type*) [CommRing B] (L : Type*) [Field L] [Algebra B L] (Ω : Type*) [Field Ω]
  [Algebra L Ω] [Algebra B Ω] [IsScalarTower B L Ω]

/-- The maximal unramified extension `L_nr` of `L = Frac B` inside the algebraic closure `Ω`: the
compositum of the finite subextensions `E/L` of `Ω` whose ring of integers `𝒪_E` (the integral
closure of `B` in `E`) is (formally) unramified over `B`.
See more: Hazewinkel, Formal Groups and Applications, (23.2.1).
Catalogue: ht-not-b-nr-and-b-hat-nr-the-rings-of-integers-of-the-maximal-unram. -/
def maximalUnramifiedExtension : IntermediateField L Ω :=
  ⨆ (E : IntermediateField L Ω) (_ : FiniteDimensional L E)
    (_ : Algebra.FormallyUnramified B (integralClosure B E)), E

/-- `B_nr`, the ring of integers of `L_nr`: the integral closure of `B` in `L_nr`.
See more: Hazewinkel, Formal Groups and Applications, (23.2.1).
Catalogue: ht-not-b-nr-and-b-hat-nr-the-rings-of-integers-of-the-maximal-unram. -/
def maximalUnramifiedIntegers : Subalgebra B (maximalUnramifiedExtension B L Ω) :=
  integralClosure B (maximalUnramifiedExtension B L Ω)

/-- `B̂_nr`, the completion of the ring of integers `B_nr` of `L_nr`: the `𝔪_B`-adic completion
of `B_nr` (`𝔪_B B_nr` is the maximal ideal of `B_nr`, `L_nr/L` being unramified).
See more: Hazewinkel, Formal Groups and Applications, (23.2.1).
Catalogue: ht-not-b-nr-and-b-hat-nr-the-rings-of-integers-of-the-maximal-unram. -/
abbrev completedMaximalUnramifiedIntegers [IsLocalRing B] : Type _ :=
  AdicCompletion ((IsLocalRing.maximalIdeal B).map
    (algebraMap B (maximalUnramifiedIntegers B L Ω))) (maximalUnramifiedIntegers B L Ω)

end Unramified

open scoped LinearAlgebra.Projectivization in
/-- The `C`-points of Drinfeld's symmetric space `Ω^d` over `K` (`C ⊃ K`, e.g. `ℂ_p`): the points
`[x₀ : ⋯ : x_d]` of `ℙ^d(C)` lying on no `K`-rational hyperplane, i.e. `Σ aᵢxᵢ ≠ 0` for every
nonzero `a ∈ K^{d+1}`. `Ω^0` is the point `ℙ^0`.
See more: Hazewinkel, Formal Groups and Applications, (B.3.4), unnumbered (reporting Drinfel'd
[135]).
Catalogue: ht-def-drinfeld-upper-half-space. -/
def drinfeldUpperHalfSpace (K C : Type*) [Field K] [Field C] [Algebra K C] (d : ℕ) :
    Set (ℙ C (Fin (d + 1) → C)) :=
  {x | ∀ a : Fin (d + 1) → K, a ≠ 0 → ∑ i, algebraMap K C (a i) * x.rep i ≠ 0}

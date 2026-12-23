import Canon.RepresentationTheory.GeometricLanglands.KacMoody.PositiveLoop
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

universe u v w

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

namespace AlgebraicGeometry.ArcGroup

open HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]

section AllRepresentations

/-- A finite projective representation that factors through a jet stage is a representation. -/
def FDRep.toRep (V : FDRep k H R) : Rep k H R where
  carrier := V.carrier
  action := V.action
  smooth v := V.smooth.imp fun n hn R' _ _ _ _ γ hγ => by
    rw [hn R' γ hγ, Module.End.one_apply]

/-- The finite projective representations form a full subcategory: the morphisms are the same. -/
def FDRep.toRepHomEquiv (V W : FDRep k H R) : (V ⟶ W) ≃ (V.toRep ⟶ W.toRep) where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.hom, f.comm⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (k H R) in
/-- Every `R`-module is a representation, on which `L⁺G_S` acts trivially. -/
def trivialRep (M : Type u) [AddCommGroup M] [Module R M] : Rep k H R where
  carrier := M
  action := { act := fun _ => 1, natural := fun _ _ _ => rfl }
  smooth _ := ⟨0, fun _ _ _ _ _ _ _ => rfl⟩

/-- A linear map is a morphism of the trivial representations. -/
def trivialRepMap {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : trivialRep k H R M ⟶ trivialRep k H R N :=
  ⟨f, fun _ _ _ _ _ _ _ => rfl⟩

variable {V W : Rep k H R} (f : V ⟶ W)

/-- The projection of `R' ⊗ W` onto `R' ⊗ W/f(V)`. -/
abbrev cokernelProj (R' : Type u) [CommRing R'] [Algebra R R'] :
    R' ⊗[R] W.carrier →ₗ[R'] R' ⊗[R] (W.carrier ⧸ LinearMap.range f.hom) :=
  (LinearMap.range f.hom).mkQ.baseChange R'

theorem cokernelProj_surjective (R' : Type u) [CommRing R'] [Algebra R R'] :
    Function.Surjective (cokernelProj f R') :=
  LinearMap.lTensor_surjective R' (Submodule.mkQ_surjective _)

/-- `L⁺G_S` preserves the kernel of the projection. -/
theorem ker_cokernelProj_le (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] (γ : ArcGroup k H R') :
    LinearMap.ker (cokernelProj f R') ≤
      (LinearMap.ker (cokernelProj f R')).comap (W.action.act R' γ) := by
  have hex : Function.Exact (f.hom.lTensor R') ((LinearMap.range f.hom).mkQ.lTensor R') :=
    lTensor_exact R' (LinearMap.exact_map_mkQ_range f.hom) (Submodule.mkQ_surjective _)
  intro x hx
  obtain ⟨y, rfl⟩ := (hex x).1 hx
  refine (hex _).2 ⟨V.action.act R' γ y, ?_⟩
  exact f.comm R' γ y

/-- The action of an element of `L⁺G_S` on `R' ⊗ W/f(V)`. -/
def cokernelAct (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    (γ : ArcGroup k H R') : Module.End R' (R' ⊗[R] (W.carrier ⧸ LinearMap.range f.hom)) :=
  ((cokernelProj f R').quotKerEquivOfSurjective (cokernelProj_surjective f R')).conj
    (Submodule.mapQ _ _ (W.action.act R' γ) (ker_cokernelProj_le f R' γ))

theorem cokernelAct_proj (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] (γ : ArcGroup k H R') (x : R' ⊗[R] W.carrier) :
    cokernelAct f R' γ (cokernelProj f R' x) = cokernelProj f R' (W.action.act R' γ x) := by
  have h : ((cokernelProj f R').quotKerEquivOfSurjective (cokernelProj_surjective f R')).symm
      (cokernelProj f R' x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [cokernelAct, LinearEquiv.conj_apply_apply, h]
  rfl

/-- The quotient `W/f(V)` of a representation by the image of a morphism. -/
def cokernelRep : Rep k H R where
  carrier := W.carrier ⧸ LinearMap.range f.hom
  action :=
    { act := fun R' _ _ _ _ =>
        { toFun := cokernelAct f R'
          map_one' := LinearMap.ext fun y => by
            obtain ⟨x, rfl⟩ := cokernelProj_surjective f R' y
            rw [cokernelAct_proj, map_one, Module.End.one_apply, Module.End.one_apply]
          map_mul' := fun γ δ => LinearMap.ext fun y => by
            obtain ⟨x, rfl⟩ := cokernelProj_surjective f R' y
            rw [cokernelAct_proj, map_mul, Module.End.mul_apply, Module.End.mul_apply,
              cokernelAct_proj, cokernelAct_proj] }
      natural := fun {R' R''} _ _ _ _ _ _ _ _ φ γ y => by
        obtain ⟨x, rfl⟩ := cokernelProj_surjective f R' y
        have h : ∀ z : R' ⊗[R] W.carrier, φ.toLinearMap.rTensor _ (cokernelProj f R' z) =
            cokernelProj f R'' (φ.toLinearMap.rTensor _ z) := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => rfl
          | add a b ha hb => simp only [map_add, ha, hb]
        change φ.toLinearMap.rTensor _ (cokernelAct f R' γ _) = cokernelAct f R'' _ _
        rw [cokernelAct_proj, h, h, cokernelAct_proj, W.action.natural] }
  smooth := fun y => by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
    refine (W.smooth w).imp fun n hn R' _ _ _ _ γ hγ => ?_
    change cokernelAct f R' γ (cokernelProj f R' (1 ⊗ₜ w)) = cokernelProj f R' (1 ⊗ₜ w)
    rw [cokernelAct_proj, hn R' γ hγ]

/-- The projection onto the quotient by the image is a morphism. -/
def toCokernelRep : W ⟶ cokernelRep f :=
  ⟨(LinearMap.range f.hom).mkQ, fun R' _ _ _ _ γ x => (cokernelAct_proj f R' γ x).symm⟩

/-- The zero morphism. -/
def zeroHom (V W : Rep k H R) : V ⟶ W :=
  ⟨0, fun R' _ _ _ _ γ x => by simp only [LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]⟩

/-- **A morphism of representations is an epimorphism exactly when it is surjective**, over any base:
the quotient of a representation by the image of a morphism is a representation. -/
theorem Rep.epi_iff_surjective : Epi f ↔ Function.Surjective f.hom := by
  constructor
  · intro hf
    have h : toCokernelRep f = zeroHom W (cokernelRep f) := by
      rw [← cancel_epi f]
      refine Rep.Hom.ext (LinearMap.ext fun v => ?_)
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩
    intro w
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun (congrArg Rep.Hom.hom h) w)
  · exact fun hf => ⟨fun g h e => Rep.Hom.ext (LinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := hf w
      exact LinearMap.congr_fun (congrArg Rep.Hom.hom e) v)⟩

/-- Multiplication by `r` on the trivial representation `R` is an epimorphism only if `r` is a
unit. -/
theorem isUnit_of_epi (r : R)
    (h : Epi (trivialRepMap (k := k) (H := H) (LinearMap.mulLeft R r))) : IsUnit r := by
  obtain ⟨s, hs⟩ := (Rep.epi_iff_surjective _).1 h (1 : R)
  exact IsUnit.of_mul_eq_one s hs

/-- Over the polynomial ring the module `k[x]/(x)`, which is not projective, is a representation: it
is not zero and `x` acts on it by `0`. -/
theorem exists_rep_X_smul_eq_zero : ∃ V : Rep k H (Polynomial k),
    Nontrivial V.carrier ∧ ∀ v : V.carrier, (Polynomial.X : Polynomial k) • v = 0 := by
  refine ⟨trivialRep k H _ (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}),
    Ideal.Quotient.nontrivial_iff.2 ?_, fun v => ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_top]
    exact Polynomial.not_isUnit_X
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mul_mem_right p _ (Ideal.mem_span_singleton_self _))

end AllRepresentations

section Character

/-- Evaluation `G(A) → A` at a grouplike element `χ ∈ H` (a character of `G`). -/
def evalGroupLike {A : Type u} [CommRing A] [Algebra k A] {χ : H} (hχ : IsGroupLikeElem k χ) :
    Points k H A →* A where
  toFun γ := (γ : WithConv (H →ₐ[k] A)) χ
  map_one' := by rw [Units.val_one, AlgHom.convOne_apply, hχ.counit_eq_one, map_one]
  map_mul' γ δ := by
    rw [Units.val_mul, AlgHom.convMul_apply, hχ.comul_eq_tmul_self,
      Algebra.TensorProduct.lift_tmul]

/-- `1 ∈ H` is grouplike (the trivial character). -/
theorem isGroupLikeElem_one' : IsGroupLikeElem k (1 : H) :=
  ⟨Bialgebra.counit_one, by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩

/-- `φ ⊗ id` is semilinear for the left scalar actions. -/
theorem rTensor_smul {R' R'' : Type u} [CommRing R'] [Algebra R R'] [CommRing R''] [Algebra R R'']
    (φ : R' →ₐ[R] R'') (c : R') (x : R' ⊗[R] R) :
    φ.toLinearMap.rTensor R (c • x) = φ c • φ.toLinearMap.rTensor R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a b => simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, smul_eq_mul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The one-dimensional representation `γ ↦ χ(γ(0))` of `L⁺G_S` on `R` for a character
`χ` of `G`; it factors through `G^1 = G`. -/
abbrev character {χ : H} (hχ : IsGroupLikeElem k χ) : FDRep k H R where
  carrier := R
  action :=
  { act := fun R' _ _ _ _ => (algebraMap R' (Module.End R' (R' ⊗[R] R))).toMonoidHom.comp
      ((PowerSeries.constantCoeff (R := R')).toMonoidHom.comp (evalGroupLike hχ))
    natural := fun {R' R''} _ _ _ _ _ _ _ _ φ γ x => by
      show φ.toLinearMap.rTensor R (algebraMap R' (Module.End R' (R' ⊗[R] R))
        (PowerSeries.constantCoeff (evalGroupLike hχ γ)) x) =
        algebraMap R'' (Module.End R'' (R'' ⊗[R] R)) (PowerSeries.constantCoeff
          (PowerSeries.map (φ.restrictScalars k : R' →+* R'') (evalGroupLike hχ γ)))
          (φ.toLinearMap.rTensor R x)
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, rTensor_smul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
      rfl }
  smooth := ⟨1, fun R' _ _ _ _ γ hγ => by
    have h1 := congrArg (evalGroupLike hχ) ((MonoidHom.mem_ker).mp hγ)
    rw [map_one] at h1
    change Ideal.Quotient.mk _ (evalGroupLike hχ γ) = 1 at h1
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, pow_one,
      Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, map_one, sub_eq_zero] at h1
    show algebraMap R' (Module.End R' (R' ⊗[R] R))
      (PowerSeries.constantCoeff (evalGroupLike hχ γ)) = 1
    rw [h1, map_one]⟩

/-- `Hom(1, χ) = 0` in `FDRep`: if some `γ ∈ L⁺G(R)` has `χ(γ(0)) - 1` a unit, every morphism
from the trivial representation to `χ` vanishes (morphisms intertwine the actions). -/
theorem FDRep.hom_character_eq_zero {χ : H} (hχ : IsGroupLikeElem k χ) (γ : ArcGroup k H R)
    (hγ : IsUnit (PowerSeries.constantCoeff (evalGroupLike hχ γ) - 1))
    (f : character (R := R) (isGroupLikeElem_one' (k := k) (H := H)) ⟶ character hχ) :
    f.hom = 0 := by
  refine LinearMap.ext fun r => ?_
  have h := f.comm R γ (1 ⊗ₜ r)
  change f.hom.lTensor R (algebraMap R (Module.End R (R ⊗[R] R))
    (PowerSeries.constantCoeff (evalGroupLike isGroupLikeElem_one' γ)) (1 ⊗ₜ r)) =
    algebraMap R (Module.End R (R ⊗[R] R)) (PowerSeries.constantCoeff (evalGroupLike hχ γ))
      (f.hom.lTensor R (1 ⊗ₜ r)) at h
  have h1 : evalGroupLike (A := PowerSeries R) (isGroupLikeElem_one' (k := k) (H := H)) γ = 1 :=
    map_one (γ : WithConv (H →ₐ[k] PowerSeries R)).ofConv
  rw [h1, map_one, map_one, Module.End.one_apply, Module.algebraMap_end_apply] at h
  have h3 := congrArg (TensorProduct.lid R R) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.smul_tmul', TensorProduct.lid_tmul, smul_eq_mul,
    mul_one, one_mul] at h3
  have h4 : (PowerSeries.constantCoeff (evalGroupLike hχ γ) - 1) * f.hom r = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]; exact h3.symm
  rw [hγ.mul_right_eq_zero] at h4
  simpa using h4

/-- The same vanishing in the category of all representations. -/
theorem rep_hom_character_subsingleton {χ : H} (hχ : IsGroupLikeElem k χ) (γ : ArcGroup k H R)
    (hγ : IsUnit (PowerSeries.constantCoeff (evalGroupLike hχ γ) - 1)) :
    Subsingleton ((character (R := R) (isGroupLikeElem_one' (k := k) (H := H))).toRep ⟶
      (character (R := R) hχ).toRep) :=
  ⟨fun f f' => (FDRep.toRepHomEquiv _ _).symm.injective (FDRep.Hom.ext (by
    rw [FDRep.hom_character_eq_zero hχ γ hγ, FDRep.hom_character_eq_zero hχ γ hγ]))⟩

end Character

/-- For the trivial group `G = Spec k`, `G(A)` is trivial. -/
instance subsingleton_points_trivial (A : Type u) [CommRing A] [Algebra k A] :
    Subsingleton (Points k k A) :=
  ⟨fun _ _ => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩

/-- Degenerate: `G^0 = G(R'[[t]]/t⁰) = G(0)` is trivial, so `congruence 0 = L⁺G(R')` and
smoothness at `n = 0` is a trivial action. -/
theorem congruence_zero_eq_top (R' : Type u) [CommRing R'] [Algebra k R'] :
    congruence k H R' 0 = ⊤ := by
  refine eq_top_iff.2 fun γ _ => (MonoidHom.mem_ker).2 ?_
  have : Subsingleton (PowerSeries R' ⧸ Ideal.span {(PowerSeries.X : PowerSeries R') ^ 0}) := by
    rw [pow_zero, Ideal.span_singleton_one]; infer_instance
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => Subsingleton.elim _ _))

/-- Degenerate: for the trivial group `H = k`, every action of `L⁺G_S` is trivial. -/
theorem Action.act_trivialGroup {V : Type w} [AddCommGroup V] [Module R V]
    (A : Action k k R V) (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] (γ : ArcGroup k k R') : A.act R' γ = 1 := by
  rw [Subsingleton.elim γ 1, map_one]

/-- Degenerate: over `S = Spec 0` (`R` subsingleton) every carrier is zero. -/
theorem FDRep.subsingleton_carrier [Subsingleton R] (V : FDRep k H R) :
    Subsingleton V.carrier :=
  Module.subsingleton R V.carrier

/-- Non-instance: the compact generators are finite, so no carrier over `R = k` is
`k^{(ℕ)}`. -/
theorem FDRep.not_equiv_finsupp (V : FDRep k H k) : IsEmpty (V.carrier ≃ₗ[k] (ℕ →₀ k)) :=
  ⟨fun e => by
    have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e
    exact (not_finite_iff_infinite.mpr inferInstance)
      (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ)))⟩

section KL

open LieAlgebra LieAlgebra.FormalAffineKacMoody

variable [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g] {κ : LinearMap.BilinForm k g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {P : HarishChandraPair k H g κ hκ hκs}

/-- In `KL(G, κ)`, if `L⁺G(k[ε])` acts trivially then `𝔤[[t]]` acts by zero. -/
theorem KazhdanLusztig.loop_smul_eq_zero (M : KazhdanLusztig.{u, v, w} k H g κ hκ hκs P)
    (h : ∀ γ : ArcGroup k H (DualNumber k), M.action.act (DualNumber k) γ = 1)
    {u : formalLoopAlgebra k g} (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (m : M.carrier) :
    loop k g κ hκ hκs u • m = 0 := by
  obtain ⟨γ, hγ⟩ := P.lie_surj u hu
  have h1 := M.lie_act γ m
  rw [h, Module.End.one_apply, left_eq_add] at h1
  have h2 := congrArg (TensorProduct.lid k M.carrier ∘ (TrivSqZeroExt.sndHom k k).rTensor _) h1
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, TrivSqZeroExt.sndHom_apply,
    DualNumber.snd_eps, TensorProduct.lid_tmul, one_smul, map_zero] at h2
  rw [← hγ, h2]

/-- In `KL(G, κ)`, if `L⁺G(k)` acts trivially then `Ad γ u` acts as `u`. -/
theorem KazhdanLusztig.Ad_smul_eq (M : KazhdanLusztig.{u, v, w} k H g κ hκ hκs P)
    (h : ∀ γ : ArcGroup k H k, M.action.act k γ = 1) (γ : ArcGroup k H k)
    (u : Enveloping k g κ hκ hκs) (m : M.carrier) : P.Ad γ u • m = u • m := by
  have h1 := M.Ad_act γ u m
  simp only [h, Module.End.one_apply, TensorProduct.lid_tmul, one_smul] at h1
  exact h1.symm

/-- Degenerate: for the trivial group `H = k`, `Lie(L⁺G) = 0`, so every pair forces
`loop u = 0` in `U_κ(ĝ)` for `u ∈ 𝔤[[t]]`. -/
theorem HarishChandraPair.loop_eq_zero_of_trivialGroup (P : HarishChandraPair k k g κ hκ hκs)
    {u : formalLoopAlgebra k g} (hu : u ∈ FormalLoopAlgebra.congruence k g 0) :
    loop k g κ hκ hκs u = 0 := by
  obtain ⟨γ, hγ⟩ := P.lie_surj u hu
  have h1 := P.lie_mul 1 1
  rw [mul_one, left_eq_add] at h1
  rw [← hγ, Subsingleton.elim γ 1, h1]

/-- In `KL(G, κ)`, an `L⁺G`-equivariant `k`-linear map commutes with `𝔤[[t]] ⊂ ĝ_κ`: the
derivative law identifies the `𝔤[[t]]`-action with the `k[ε]`-points of the action. -/
theorem KazhdanLusztig.map_loop_smul (M N : KazhdanLusztig.{u, v, w} k H g κ hκ hκs P)
    (f : M.carrier →ₗ[k] N.carrier) (hf : M.action.IsEquivariant N.action f)
    {u : formalLoopAlgebra k g} (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (m : M.carrier) :
    f (loop k g κ hκ hκs u • m) = loop k g κ hκ hκs u • f m := by
  obtain ⟨γ, hγ⟩ := P.lie_surj u hu
  have h := hf (DualNumber k) γ (1 ⊗ₜ m)
  rw [M.lie_act, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, N.lie_act,
    add_right_inj] at h
  have h2 := congrArg (TensorProduct.lid k N.carrier ∘ (TrivSqZeroExt.sndHom k k).rTensor _) h
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, TrivSqZeroExt.sndHom_apply,
    DualNumber.snd_eps, TensorProduct.lid_tmul, one_smul] at h2
  rw [← hγ, h2]

end KL

end AlgebraicGeometry.ArcGroup

namespace CategoryTheory.Functor

/-- `n ↦ n`, `ℕ ⥤ WithTop ℕ`. -/
abbrev natToTop : ℕ ⥤ WithTop ℕ := Monotone.functor (f := WithTop.some) fun _ _ h =>
  WithTop.coe_le_coe.2 h

/-- `⊤ = colim_n n` in `WithTop ℕ`. -/
def topIsColimit : IsColimit (⟨⊤, { app := fun _ => homOfLE le_top }⟩ : Cocone natToTop) where
  desc s := homOfLE <| by
    have hs : ∀ n : ℕ, (n : WithTop ℕ) ≤ s.pt := fun n => leOfHom (s.ι.app n)
    cases h : s.pt with
    | top => exact le_rfl
    | coe m => exact absurd (WithTop.coe_le_coe.1 (h ▸ hs (m + 1))) (Nat.not_succ_le_self m)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- Compactness is tested after `oblv`: an object sent to `⊤ ∈ WithTop ℕ` (not finitely
presentable, `⊤ = colim n`) is not in the compact-image part, though it is compact in
`Discrete PUnit`. -/
theorem not_compactImage_top : ¬ (Functor.fromPUnit (⊤ : WithTop ℕ)).compactImage ⟨⟨⟩⟩ := by
  intro hX
  have : IsFinitelyPresentable.{0} (⊤ : WithTop ℕ) := hX
  obtain ⟨j, p, -⟩ := IsFinitelyPresentable.exists_hom_of_isColimit topIsColimit (𝟙 _)
  exact WithTop.not_top_le_coe j (leOfHom p)

/-- `C^{H,ren}` has filtered colimits (it is an ind-completion). -/
theorem renormalized_hasFilteredColimits {C : Type*} [Category C] {E : Type*} [Category E]
    (oblv : E ⥤ C) : HasFilteredColimits oblv.Renormalized := inferInstance

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- Admitting instance: for `oblv = 𝟭 (Type u)` the point `PUnit` (finite, hence finitely
presentable) lies in the compact-image part. -/
theorem compactImage_id_punit : (𝟭 (Type u)).compactImage PUnit.{u + 1} :=
  HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff PUnit.{u + 1}).2 inferInstance)

/-- Characterisation (1.3): when the left Kan extension is pointwise, `renormalizedForget`
restricts along `Ind.yoneda` to the inclusion of the compact-image objects. -/
theorem yoneda_comp_renormalizedForget {C : Type*} [Category C] {E : Type*} [Category E]
    (oblv : E ⥤ C) [Ind.yoneda.HasPointwiseLeftKanExtension oblv.compactImage.ι] :
    Nonempty (Ind.yoneda ⋙ oblv.renormalizedForget ≅ oblv.compactImage.ι) := by
  have h := Ind.yoneda.isPointwiseLeftKanExtensionLeftKanExtensionUnit oblv.compactImage.ι
  have : IsIso (Ind.yoneda.leftKanExtensionUnit oblv.compactImage.ι) := h.isIso_hom
  exact ⟨(asIso (Ind.yoneda.leftKanExtensionUnit oblv.compactImage.ι)).symm⟩

end CategoryTheory.Functor


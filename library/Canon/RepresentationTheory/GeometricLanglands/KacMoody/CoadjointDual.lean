import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Algebra.TrivSqZeroExt.Basic

universe u v

open LieModule.Cohomology TensorProduct LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SymmetricAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The derivation of `S(M)` extending `f : M → S(M)`: the `ε`-part of `m ↦ m + ε f(m)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.2, p. 247, prose.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
noncomputable def extendDerivation (f : M →ₗ[R] SymmetricAlgebra R M) :
    Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M) :=
  let φ : SymmetricAlgebra R M →ₐ[R] TrivSqZeroExt (SymmetricAlgebra R M) (SymmetricAlgebra R M) :=
    lift { toFun := fun m => .inl (ι R M m) + .inr (f m)
           map_add' := fun m n => by
             ext <;> simp only [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add,
               TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
               TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero,
               zero_add, add_add_add_comm]
           map_smul' := fun r m => by
             ext <;> simp only [map_smul, TrivSqZeroExt.inl_smul, TrivSqZeroExt.inr_smul,
               TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_inl,
               TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
               TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, smul_zero, add_zero, zero_add,
               RingHom.id_apply, smul_add] }
  have hfst (a : SymmetricAlgebra R M) : (φ a).fst = a := AlgHom.congr_fun
    (show (TrivSqZeroExt.fstHom R _ _).comp φ = AlgHom.id R _ from
      algHom_ext <| LinearMap.ext fun m => by
        simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, Function.comp_apply,
          lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.fstHom_apply,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          AlgHom.coe_id, id_eq, φ]) a
  Derivation.mk' { toFun := fun a => (φ a).snd
                   map_add' := by simp only [map_add, TrivSqZeroExt.snd_add, implies_true]
                   map_smul' := by simp only [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply,
                     implies_true] }
    fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hfst,
        op_smul_eq_mul, smul_eq_mul]
      ring

/-- The biderivation `{·,·}` of `S(M)` with `{x, y} = β x y` on `M`: `{a, b} = D_b(a)`, `D_b` the
derivation extending `x ↦ D_x(b)` and `D_x` the derivation extending `β x`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.2, p. 247, prose.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
noncomputable def biderivation (β : M →ₗ[R] M →ₗ[R] SymmetricAlgebra R M) :
    SymmetricAlgebra R M →ₗ[R] SymmetricAlgebra R M →ₗ[R] SymmetricAlgebra R M :=
  have hι (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) : extendDerivation f (ι R M m) = f m := by
    simp only [extendDerivation, Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, lift_ι_apply,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  have hext (D₁ D₂ : Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M))
      (h : ∀ m, D₁ (ι R M m) = D₂ (ι R M m)) : D₁ = D₂ := by
    ext a
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => simp only [Derivation.map_algebraMap]
    | ι m => exact h m
    | mul a b ha hb => simp only [Derivation.leibniz, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  let E : (M →ₗ[R] SymmetricAlgebra R M) →ₗ[R] Module.End R (SymmetricAlgebra R M) :=
    { toFun := fun f => (extendDerivation f).toLinearMap
      map_add' := fun f g => LinearMap.ext fun a => DFunLike.congr_fun (hext _
        (extendDerivation f + extendDerivation g) fun m => by
          simp only [Derivation.add_apply, hι, LinearMap.add_apply]) a
      map_smul' := fun r f => LinearMap.ext fun a => DFunLike.congr_fun (hext _
        (r • extendDerivation f) fun m => by
          simp only [Derivation.smul_apply, hι, LinearMap.smul_apply]) a }
  (E ∘ₗ (E ∘ₗ β).flip).flip

end SymmetricAlgebra

namespace LieAlgebra

section Bracket

variable (k : Type u) [CommRing k] (L : Type v) [LieRing L] [LieAlgebra k L]

/-- The Kirillov–Kostant(–Souriau) bracket on the functions `S(L)` on `L*`: the biderivation with
`{x, y} = [x, y]` for `x, y ∈ L`, i.e. `{f, g}(ξ) = ξ([df, dg])`. For `L = 𝔤̂ ⊗ K` it is the
Kirillov bracket on the polynomial functions on `(𝔤̂ ⊗ K)*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.2, p. 247, prose.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
noncomputable def kirillovKostantBracket :
    SymmetricAlgebra k L →ₗ[k] SymmetricAlgebra k L →ₗ[k] SymmetricAlgebra k L :=
  SymmetricAlgebra.biderivation ((ad k L).toLinearMap.compr₂ (SymmetricAlgebra.ι k L))

variable {L}

/-- The Poisson structure induced on the hyperplane `l(1) = 1` of the dual of the central extension
`L̂ = L ⊕ k·1` by `c` (for `L̂ = 𝔤̂_κ`, on `Conn_G(D×)`): on its functions `S(L)`, the biderivation
with `{x, y} = [x, y] + c(x, y)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§4.3, p. 39, unnumbered.
Catalogue: rt-def-lie-poisson-structure. -/
noncomputable def levelOneKirillovKostantBracket (c : twoCocycle k L (TrivialLieModule k L k)) :
    SymmetricAlgebra k L →ₗ[k] SymmetricAlgebra k L →ₗ[k] SymmetricAlgebra k L :=
  SymmetricAlgebra.biderivation ((ad k L).toLinearMap.compr₂ (SymmetricAlgebra.ι k L) +
    (c : L →ₗ[k] L →ₗ[k] TrivialLieModule k L k).compr₂
      (Algebra.linearMap k (SymmetricAlgebra k L) ∘ₗ (TrivialLieModule.equiv k L k).toLinearMap))

/-- The level-one part `L̂*₁` of the dual of `L̂ = L ⊕ k·1`: the functionals with `l(1) = 1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
def levelOneDual (c : twoCocycle k L (TrivialLieModule k L k)) :
    Set (Module.Dual k (ofTwoCocycle c)) :=
  {l | l (ofProd c (0, (TrivialLieModule.equiv k L k).symm 1)) = 1}

end Bracket

variable (k : Type u) [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]

section Gauge

variable {k} {Γ : Type*} [Group Γ]

/-- The gauge action of `γ ∈ G(K)` on connections `d + η dt` on the trivial bundle on `Spec k((t))`
(`η ∈ 𝔤((t))`, the `dt` convention of `connectionFunctional`): `γ(d + η dt)γ⁻¹ = d + η' dt` with
`η' = Ad γ (η - t⁻¹ θ(γ))`, since `dγ γ⁻¹ = Ad γ (γ⁻¹dγ) = Ad γ (t⁻¹ θ(γ)) dt`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
noncomputable def LoopGroupAction.gaugeAction (A : LoopGroupAction k g Γ) (γ : Γ)
    (η : formalLoopAlgebra k g) : formalLoopAlgebra k g :=
  A.Ad γ (η - (LinearMap.mulLeft k (HahnSeries.single (-1) (1 : k) : LaurentSeries k)).rTensor g
    (A.mc γ))

end Gauge

variable [CharZero k]

/-- The continuous level-one dual `(𝔤̂ ⊗ K)*₁` of `𝔤̂_Φ = 𝔤((t)) ⊕ k·1`: the functionals with
`l(1) = 1` that vanish on `tᴺ𝔤[[t]]` for some `N`, i.e. are continuous for the `t`-adic topology
on `𝔤((t))` and the discrete one on `k`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
def continuousLevelOneDual (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) : Set (Module.Dual k (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs))) :=
  {l | l ∈ levelOneDual k (kacMoodyCocycle k g Φ hΦ hΦs) ∧ ∃ N : ℤ, ∀ (f : LaurentSeries k) (x : g),
    (∀ n < N, f.coeff n = 0) → l (ofProd _ (f ⊗ₜ x, 0)) = 0}

/-- The connection `d + η dt` on the trivial bundle on `Spec k((t))` (`η ∈ 𝔤((t))`) as a point of
`(𝔤̂ ⊗ K)*₁`: `l(u + λ·1) = Res Φ(u, η) dt + λ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
noncomputable def connectionFunctional (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) (η : formalLoopAlgebra k g) : continuousLevelOneDual k Φ hΦ hΦs :=
  let res : LinearMap.BilinForm k (formalLoopAlgebra k g) :=
    LinearMap.BilinForm.tmul
      ((LinearMap.mul k (LaurentSeries k)).compr₂ (HahnSeries.coeff.linearMap (-1))) Φ
  have hcont : ∃ N : ℤ, ∀ (f : LaurentSeries k) (x : g),
      (∀ n < N, f.coeff n = 0) → res (f ⊗ₜ x) η = 0 := by
    induction η using TensorProduct.induction_on with
    | zero => exact ⟨0, fun f x _ => map_zero _⟩
    | add η η' hη hη' =>
      obtain ⟨N, hN⟩ := hη
      obtain ⟨N', hN'⟩ := hη'
      refine ⟨max N N', fun f x hf => ?_⟩
      rw [map_add, hN f x fun n hn => hf n (lt_max_of_lt_left hn),
        hN' f x fun n hn => hf n (lt_max_of_lt_right hn), add_zero]
    | tmul h y =>
      refine ⟨1 - h.order, fun f x hf => ?_⟩
      have hvan (j : ℤ) (hj : j < 1) : (f * h).coeff j = 0 := by
        rcases eq_or_ne h 0 with rfl | hh
        · rw [mul_zero, HahnSeries.coeff_zero]
        · have hf' : ((1 - h.order : ℤ) : WithTop ℤ) ≤ f.orderTop :=
            HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hf j (WithTop.coe_lt_coe.mp hj)
          have hm : f.orderTop + h.orderTop ≤ (f * h).orderTop := HahnSeries.orderTop_add_le_mul
          have hlt : (j : WithTop ℤ) < (f * h).orderTop := by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero hh] at hm
            refine lt_of_lt_of_le ?_ ((add_le_add hf' le_rfl).trans hm)
            rw [← WithTop.coe_add, WithTop.coe_lt_coe]
            omega
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop hlt
      simp (disch := omega) only [res, LinearMap.BilinForm.tensorDistrib_tmul,
        LinearMap.compr₂_apply, LinearMap.mul_apply', HahnSeries.coeff.linearMap_apply,
        ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply,
        hvan, smul_zero]
  ⟨{ toFun := fun x => res ((ofProd _).symm x).1 η +
       TrivialLieModule.equiv k _ k ((ofProd _).symm x).2
     map_add' := fun x y => by
       simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel
     map_smul' := fun r x => by
       simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
         smul_eq_mul, RingHom.id_apply, mul_add] },
   by simp only [levelOneDual, Set.mem_ofPred_eq, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply, map_zero, LinearMap.zero_apply, LinearEquiv.apply_symm_apply,
        zero_add],
   hcont.imp fun N hN f x hf => by
     simpa only [LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, map_zero, add_zero]
       using hN f x hf⟩

section LoopGroup

variable {k} {Γ : Type*} [Group Γ]

/-- The adjoint action of `γ ∈ G(K)` on `𝔤̂_Φ = 𝔤((t)) ⊕ k·1` for an invariant symmetric `Φ`:
`u + λ·1 ↦ Ad γ u + (λ + Res Φ(u, γ⁻¹dγ))·1`, where `Res Φ(u, γ⁻¹dγ) = coeff₀ Φ(u, θ(γ))`
(`γ⁻¹dγ = θ(γ) dt/t`). At `Φ = -½ Tr(ad · ad)` it is `LoopGroupAction.kacMoodyAd`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
noncomputable def LoopGroupAction.kacMoodyAdOf (Φ : LinearMap.BilinForm k g)
    (hΦ : Φ.lieInvariant g) (hΦs : Φ.IsSymm) (A : LoopGroupAction k g Γ) (γ : Γ) :
    ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs) →ₗ[k]
      ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs) where
  toFun x := ofProd _ (A.Ad γ ((ofProd _).symm x).1, ((ofProd _).symm x).2 +
    (TrivialLieModule.equiv k _ k).symm ((constantPairing k).tmul Φ ((ofProd _).symm x).1 (A.mc γ)))
  map_add' x y := by
    rw [← of_add]; congr 1
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
      Prod.mk_add_mk, Prod.mk.injEq, true_and]
    abel
  map_smul' r x := by
    rw [← of_smul]; congr 1
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      Prod.smul_mk, smul_add, RingHom.id_apply]
    rw [LinearMapClass.map_smul_of_tower]

/-- The coadjoint action of `γ ∈ G(K)` on `(𝔤̂_Φ)*`, dual to `LoopGroupAction.kacMoodyAdOf`:
`(γ · l)(x) = l(Ad γ⁻¹ x)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
noncomputable def LoopGroupAction.kacMoodyCoadjoint (Φ : LinearMap.BilinForm k g)
    (hΦ : Φ.lieInvariant g) (hΦs : Φ.IsSymm) (A : LoopGroupAction k g Γ) (γ : Γ) :
    Module.Dual k (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs)) →ₗ[k]
      Module.Dual k (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs)) :=
  (A.kacMoodyAdOf Φ hΦ hΦs γ⁻¹).dualMap

end LoopGroup

/-- The derivation `d = t∂ₜ` of `𝔤̂_κ = 𝔤((t)) ⊕ k·1`: `d(u + λ·1) = t∂ₜu`.
See more: Frenkel, Langlands correspondence for loop groups, §4.3.3, p. 125, proof of Prop. 4.3.9.
Catalogue: rt-con-extended-affine-kac-moody-algebra-cd-enveloping-algebra. -/
noncomputable def kacMoodyEulerDerivation (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) : LieDerivation k (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs))
      (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs)) :=
  let E := (eulerDerivation k).toLinearMap.rTensor g
  have zl (w : LaurentSeries k ⊗[k] g) : ⁅(0 : LaurentSeries k ⊗[k] g), w⁆ = 0 := zero_lie w
  have lz (w : LaurentSeries k ⊗[k] g) : ⁅w, (0 : LaurentSeries k ⊗[k] g)⁆ = 0 := lie_zero w
  have al (w w' z : LaurentSeries k ⊗[k] g) : ⁅w + w', z⁆ = ⁅w, z⁆ + ⁅w', z⁆ := add_lie w w' z
  have la (w w' z : LaurentSeries k ⊗[k] g) : ⁅z, w + w'⁆ = ⁅z, w⁆ + ⁅z, w'⁆ := lie_add z w w'
  have hL (u v : formalLoopAlgebra k g) : E ⁅u, v⁆ = ⁅u, E v⁆ - ⁅v, E u⁆ := by
    induction u using TensorProduct.induction_on with
    | zero => simp only [zl, lz, map_zero, sub_zero]
    | add u u' hu hu' => simp only [al, la, map_add, hu, hu']; abel
    | tmul f x =>
      induction v using TensorProduct.induction_on with
      | zero => simp only [zl, lz, map_zero, sub_zero]
      | add v v' hv hv' => simp only [al, la, map_add, hv, hv']; abel
      | tmul h y =>
        simp only [E, ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
          Derivation.leibniz, smul_eq_mul, add_tmul]
        rw [← lie_skew y x, tmul_neg, sub_neg_eq_add]
  have hB : ((residuePairing k).tmul Φ).compl₂ E = (((residuePairing k).tmul Φ).compl₂ E).flip :=
    TensorProduct.ext' fun f x ↦ TensorProduct.ext' fun h y ↦ by
      simp only [LinearMap.compl₂_apply, LinearMap.flip_apply, E, LinearMap.rTensor_tmul,
        LinearMap.BilinForm.tensorDistrib_tmul, residuePairing, constantPairing,
        LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.mul_apply', Derivation.coeFn_coe,
        hΦs.eq x y, mul_comm]
  have hC (u v : formalLoopAlgebra k g) :
      (kacMoodyCocycle k g Φ hΦ hΦs : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g →ₗ[k]
        TrivialLieModule k (formalLoopAlgebra k g) k) u (E v) - (kacMoodyCocycle k g Φ hΦ hΦs :
        formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g →ₗ[k]
        TrivialLieModule k (formalLoopAlgebra k g) k) v (E u) = 0 :=
    sub_eq_zero.mpr (congrArg (TrivialLieModule.equiv k _ k).symm (LinearMap.congr_fun₂ hB u v))
  have hsub (x y : ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs)) :
      (ofProd _).symm (x - y) = (ofProd _).symm x - (ofProd _).symm y := rfl
  { toFun := fun a => ofProd _ (E ((ofProd _).symm a).1, 0)
    map_add' := fun a b => by
      rw [← of_add, of_symm_add, Prod.fst_add, map_add, Prod.mk_add_mk, add_zero]
    map_smul' := fun r a => by rw [← of_smul, of_symm_smul, Prod.smul_fst, map_smul, Prod.smul_mk,
      smul_zero, RingHom.id_apply]
    leibniz' := fun a b => (ofProd _).symm.injective <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hsub, bracket_ofTwoCocycle,
        Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero, Prod.mk_sub_mk,
        hL, hC] }

section Extended

/-- The extended affine Kac–Moody algebra `𝔤̂' = kd ⋉ 𝔤̂_κ`, `[d, u] = t∂ₜu`, `[d, 1] = 0`.
See more: Frenkel, Langlands correspondence for loop groups, §4.3.3, p. 125, proof of Prop. 4.3.9.
Catalogue: rt-con-extended-affine-kac-moody-algebra-cd-enveloping-algebra. -/
abbrev ExtendedKacMoody (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g) (hΦs : Φ.IsSymm) :
    Type _ :=
  SemiDirectSum (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs)) k
    { toFun := fun r => r • kacMoodyEulerDerivation k Φ hΦ hΦs
      map_add' := fun r s => add_smul r s _
      map_smul' := fun r s => mul_smul r s _
      map_lie' := fun {r s} => by
        simp only [Ring.lie_def, mul_comm, sub_self, zero_smul, smul_lie, lie_smul, lie_self,
          smul_zero] }

/-- The central element `1 = (0, 1)` of `𝔤̂'`, to be identified with the unit in `U'_κ(𝔤̂)`.
See more: Frenkel, Langlands correspondence for loop groups, §4.3.3, p. 125, proof of Prop. 4.3.9.
Catalogue: rt-con-extended-affine-kac-moody-algebra-cd-enveloping-algebra. -/
noncomputable def ExtendedKacMoody.one (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) : center k (ExtendedKacMoody k Φ hΦ hΦs) :=
  let c1 := ofProd (kacMoodyCocycle k g Φ hΦ hΦs) (0, (TrivialLieModule.equiv k _ k).symm 1)
  have h1 (y : ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs)) : ⁅y, c1⁆ = 0 := by
    simp only [c1, bracket_ofTwoCocycle, Equiv.symm_apply_apply, lie_zero, twoCochain_val_apply,
      map_zero, trivial_lie_zero, add_zero, sub_self]; rfl
  have h0 : ofProd (kacMoodyCocycle k g Φ hΦ hΦs) (0, 0) = 0 := rfl
  have h2 : kacMoodyEulerDerivation k Φ hΦ hΦs c1 = 0 := by
    simp only [kacMoodyEulerDerivation, LieDerivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.symm_apply_apply, map_zero, h0, c1]
  ⟨⟨c1, 0⟩, (LieModule.mem_maxTrivSubmodule ..).mpr fun x ↦
    SemiDirectSum.ext
      (by simp only [SemiDirectSum.lie_eq_mk, h1, LieHom.coe_mk, LieDerivation.coe_smul,
        Pi.smul_apply, h2, smul_zero, add_zero, zero_smul, LieDerivation.coe_zero, Pi.zero_apply,
        sub_self, lie_zero, SemiDirectSum.zero_eq_mk])
      (by simp only [SemiDirectSum.lie_eq_mk, LieHom.coe_mk, LieDerivation.coe_smul, Pi.smul_apply,
        zero_smul, LieDerivation.coe_zero, Pi.zero_apply, sub_zero, lie_zero,
        SemiDirectSum.zero_eq_mk])⟩

end Extended

end LieAlgebra

namespace UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {a : Type v} [LieRing a] [LieAlgebra k a] {H : Type*} [Ring H]
  [Algebra k H]

/-- The element `ǔ ∈ U(𝔞)` of `u ∈ H`, for the isomorphism `U(𝔞) ≅ H` induced by a Lie map
`f : 𝔞 → H` (Ginzburg: `H = H•(Ω)`, `f` the identification `𝔞 ≅ prim H`).
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §1.7, p. 18, prose.
Catalogue: rt-con-element-u-associated-u-h. -/
noncomputable def checkOf (f : a →ₗ⁅k⁆ H) (hf : Function.Bijective (lift k f)) (u : H) :
    UniversalEnvelopingAlgebra k a :=
  (AlgEquiv.ofBijective (lift k f) hf).symm u

end UniversalEnvelopingAlgebra

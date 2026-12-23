import Canon.Lemmas.Comodule.Resolution.Comparison
import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Flat.Basic

universe u w

namespace ComoduleCotensorSanity

open Coalgebra TensorProduct CategoryTheory

section Semiring

variable {R C N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid N] [Module R N]

/-- The group-like element `1` of the coalgebra `R`. -/
def oneGroupLike : GroupLike R R := ⟨1, IsGroupLikeElem.one⟩

/-- Every element of a trivial comodule is primitive, `P_C(k) = k`.
Catalogue: ht-def-cotensor-product. -/
theorem primitives_trivial_eq_top (g : GroupLike R C) :
    (LeftComodule.trivial N g).primitives g = ⊤ := by
  ext x
  simp [LeftComodule.primitives, LeftComodule.trivial]

/-- A group-like `g` is primitive in the regular comodule `C`: `Δ g = g ⊗ g`.
Catalogue: ht-def-cotensor-product. -/
theorem groupLike_mem_primitives_self (g : GroupLike R C) :
    (g : C) ∈ (LeftComodule.self R C).primitives g := by
  simp [LeftComodule.primitives, LeftComodule.self, LinearMap.mem_eqLocus]

/-- `k □_C N ≅ P_C(N)`: `1 ⊗ x ∈ k □_C N` iff `x` is primitive.
Catalogue: ht-def-cotensor-product. -/
theorem one_tmul_mem_cotensor_trivial_iff (Q : LeftComodule R C N) (g : GroupLike R C) (x : N) :
    (1 : R) ⊗ₜ[R] x ∈ (RightComodule.trivial R g).cotensor Q ↔ x ∈ Q.primitives g := by
  show TensorProduct.assoc R R C N (((RightComodule.trivial R g).coact 1) ⊗ₜ x) =
    (1 : R) ⊗ₜ Q.coact x ↔ Q.coact x = (g : C) ⊗ₜ x
  simp only [RightComodule.trivial, LinearMap.flip_apply, TensorProduct.mk_apply,
    TensorProduct.assoc_tmul]
  constructor
  · intro h
    simpa using (congrArg (TensorProduct.lid R (C ⊗[R] N)) h).symm
  · intro h
    rw [h]

/-- `Hom_C(k, N) ≅ P_C(N)`: `f : k → N` is a comodule map iff `f 1` is primitive.
Catalogue: ht-def-cotensor-product. -/
theorem mem_hom_trivial_iff (Q : LeftComodule R C N) (g : GroupLike R C) (f : R →ₗ[R] N) :
    f ∈ (LeftComodule.trivial R g).hom Q ↔ f 1 ∈ Q.primitives g := by
  show Q.coact ∘ₗ f = f.lTensor C ∘ₗ (LeftComodule.trivial R g).coact ↔
    Q.coact (f 1) = (g : C) ⊗ₜ f 1
  constructor
  · intro h
    simpa [LeftComodule.trivial] using LinearMap.congr_fun h 1
  · intro h
    exact LinearMap.ext_ring (by simpa [LeftComodule.trivial] using h)

/-- Corestriction to `k` along the counit is the trivial comodule: `(ε ⊗ 1) ν(x) = 1 ⊗ x`.
Catalogue: ht-not-the-dual-quotient-comodule. -/
theorem corestrict_counit_coact (Q : LeftComodule R C N) (x : N) :
    (Q.corestrict (counitCoalgHom R C)).coact x = (1 : R) ⊗ₜ x := by
  have h := LinearMap.congr_fun Q.counit_coact x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
  calc (Q.corestrict (counitCoalgHom R C)).coact x =
        (TensorProduct.lid R N).symm (TensorProduct.lid R N (counit.rTensor N (Q.coact x))) := by
          simp [LeftComodule.corestrict, counitCoalgHom_toLinearMap]
    _ = (1 : R) ⊗ₜ x := by rw [h, TensorProduct.lid_symm_apply]

/-- Corestriction is functorial: a `C`-comodule map `f : L → N` is a `D`-comodule map between the
corestrictions along any coalgebra map `π : C → D`.
Catalogue: ht-not-the-dual-quotient-comodule. -/
theorem corestrict_mem_hom {D L : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    [AddCommMonoid L] [Module R L] (P : LeftComodule R C L) (Q : LeftComodule R C N)
    (π : C →ₗc[R] D) {f : L →ₗ[R] N} (hf : f ∈ P.hom Q) :
    f ∈ (P.corestrict π).hom (Q.corestrict π) := by
  have hf' : Q.coact ∘ₗ f = f.lTensor C ∘ₗ P.coact := hf
  show (π : C →ₗ[R] D).rTensor N ∘ₗ Q.coact ∘ₗ f =
    f.lTensor D ∘ₗ (π : C →ₗ[R] D).rTensor L ∘ₗ P.coact
  rw [hf', ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

/-- The right `k`-coaction on `C` corestricted along the counit is `c ↦ c ⊗ 1`.
Catalogue: ht-def-coinduced-comodule. -/
theorem self_corestrict_counit_coact (c : C) :
    ((RightComodule.self R C).corestrict (counitCoalgHom R C)).coact c = c ⊗ₜ (1 : R) := by
  simp [RightComodule.corestrict, RightComodule.self, counitCoalgHom_toLinearMap,
    lTensor_counit_comul]

/-- `ν(L) ⊆ C □_C L`: the coaction lands in the coinduced comodule along the identity.
Catalogue: ht-def-coinduced-comodule. -/
theorem coact_mem_coinduced_id (Q : LeftComodule R C N) (n : N) :
    Q.coact n ∈ Q.coinduced (CoalgHom.id R C) := by
  show TensorProduct.assoc R C C N
      ((((RightComodule.self R C).corestrict (CoalgHom.id R C)).coact).rTensor N (Q.coact n)) =
    Q.coact.lTensor C (Q.coact n)
  simpa [RightComodule.corestrict, RightComodule.self, CoalgHom.id_toLinearMap] using
    LinearMap.congr_fun Q.coassoc n

/-- `C □_C L ⊆ ν(L)`: every `x ∈ C □_C L` is `ν((ε ⊗ 1) x)`, so `C □_C L ≅ L`.
Catalogue: ht-def-coinduced-comodule. -/
theorem eq_coact_of_mem_coinduced_id (Q : LeftComodule R C N) {x : C ⊗[R] N}
    (hx : x ∈ Q.coinduced (CoalgHom.id R C)) :
    x = Q.coact (TensorProduct.lid R N (counit.rTensor N x)) := by
  have h : TensorProduct.assoc R C C N
      ((((RightComodule.self R C).corestrict (CoalgHom.id R C)).coact).rTensor N x) =
      Q.coact.lTensor C x := hx
  have h0 (y : C ⊗[R] C) (n : N) : TensorProduct.lid R (C ⊗[R] N)
      (counit.rTensor (C ⊗[R] N) (TensorProduct.assoc R C C N (y ⊗ₜ n))) =
      TensorProduct.lid R C (counit.rTensor C y) ⊗ₜ n := by
    induction y using TensorProduct.induction_on <;> simp_all [add_tmul, smul_tmul']
  have h1 (y : C ⊗[R] N) : TensorProduct.lid R (C ⊗[R] N) (counit.rTensor (C ⊗[R] N)
      (TensorProduct.assoc R C C N
        ((((RightComodule.self R C).corestrict (CoalgHom.id R C)).coact).rTensor N y))) = y := by
    refine y.induction_on (by simp) (fun c n ↦ ?_) (fun y z hy hz ↦ by simp_all)
    simp [RightComodule.corestrict, RightComodule.self, CoalgHom.id_toLinearMap, h0,
      rTensor_counit_comul]
  have h2 (y : C ⊗[R] N) : TensorProduct.lid R (C ⊗[R] N)
      (counit.rTensor (C ⊗[R] N) (Q.coact.lTensor C y)) =
      Q.coact (TensorProduct.lid R N (counit.rTensor N y)) := by
    induction y using TensorProduct.induction_on <;> simp_all
  rw [← h2, ← h, h1]

/-- `(Γ//k)_* = Γ_*`: along the counit `C → k` (and `g = 1`) the quotient comodule is all of
`C ⊗ k`.
Catalogue: ht-not-the-dual-quotient-comodule. -/
theorem dualQuotient_counit_eq_top :
    CoalgHom.dualQuotient (counitCoalgHom R C) oneGroupLike = ⊤ := by
  ext x
  simp only [Submodule.mem_top, iff_true]
  show TensorProduct.assoc R C R R
      ((((RightComodule.self R C).corestrict (counitCoalgHom R C)).coact).rTensor R x) =
    ((LeftComodule.trivial R (oneGroupLike (R := R))).coact).lTensor C x
  refine x.induction_on (by simp) (fun c r ↦ ?_) (fun y z hy hz ↦ by simp_all)
  simp [self_corestrict_counit_coact, LeftComodule.trivial, oneGroupLike]

/-- `(Γ//Γ)_* = k`: along the identity every element of `Γ_* □_{Γ_*} k` is `g ⊗ r`.
Catalogue: ht-not-the-dual-quotient-comodule. -/
theorem exists_eq_of_mem_dualQuotient_id (g : GroupLike R C) {x : C ⊗[R] R}
    (hx : x ∈ CoalgHom.dualQuotient (CoalgHom.id R C) g) : ∃ r : R, x = (g : C) ⊗ₜ r :=
  ⟨TensorProduct.lid R R (counit.rTensor R x), eq_coact_of_mem_coinduced_id _ hx⟩

/-- `(Γ//Γ)_*` contains the unit `g ⊗ 1`.
Catalogue: ht-not-the-dual-quotient-comodule. -/
theorem groupLike_tmul_one_mem_dualQuotient_id (g : GroupLike R C) :
    (g : C) ⊗ₜ[R] (1 : R) ∈ CoalgHom.dualQuotient (CoalgHom.id R C) g :=
  coact_mem_coinduced_id (LeftComodule.trivial R g) 1

end Semiring

section Bialgebra

variable {R C M : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [AddCommMonoid M]
  [Module R M]

/-- The group-like element `1` of a bialgebra. -/
def bialgebraOneGroupLike : GroupLike R C := ⟨1, IsGroupLikeElem.one⟩

/-- Right unit: `M ⊗ k ≅ M` (`k` trivial along `1`) is a comodule map from the diagonal comodule.
Catalogue: ht-not-the-dual-quotient-comodule. -/
theorem rid_mem_hom_tensor_trivial (P : LeftComodule R C M) :
    (TensorProduct.rid R M).toLinearMap ∈
      (P.tensor (LeftComodule.trivial R (bialgebraOneGroupLike (R := R) (C := C)))).hom P := by
  show P.coact ∘ₗ (TensorProduct.rid R M).toLinearMap =
    (TensorProduct.rid R M).toLinearMap.lTensor C ∘ₗ
      (P.tensor (LeftComodule.trivial R (bialgebraOneGroupLike (R := R) (C := C)))).coact
  refine TensorProduct.ext' fun m r ↦ ?_
  show P.coact (TensorProduct.rid R M (m ⊗ₜ r)) = (TensorProduct.rid R M).toLinearMap.lTensor C
    ((LinearMap.mul' R C).rTensor (M ⊗[R] R)
      (TensorProduct.tensorTensorTensorComm R C M C R (P.coact m ⊗ₜ ((1 : C) ⊗ₜ r))))
  rw [TensorProduct.rid_tmul, map_smul]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [add_tmul, smul_add]
  | tmul c m' => simp [TensorProduct.smul_tmul']

/-- Left unit: `k ⊗ M ≅ M` (`k` trivial along `1`) is a comodule map from the diagonal comodule.
Catalogue: ht-not-the-dual-quotient-comodule. -/
theorem lid_mem_hom_trivial_tensor (P : LeftComodule R C M) :
    (TensorProduct.lid R M).toLinearMap ∈
      ((LeftComodule.trivial R (bialgebraOneGroupLike (R := R) (C := C))).tensor P).hom P := by
  show P.coact ∘ₗ (TensorProduct.lid R M).toLinearMap =
    (TensorProduct.lid R M).toLinearMap.lTensor C ∘ₗ
      ((LeftComodule.trivial R (bialgebraOneGroupLike (R := R) (C := C))).tensor P).coact
  refine TensorProduct.ext' fun r m ↦ ?_
  show P.coact (TensorProduct.lid R M (r ⊗ₜ m)) = (TensorProduct.lid R M).toLinearMap.lTensor C
    ((LinearMap.mul' R C).rTensor (R ⊗[R] M)
      (TensorProduct.tensorTensorTensorComm R C R C M (((1 : C) ⊗ₜ r) ⊗ₜ P.coact m)))
  rw [TensorProduct.lid_tmul, map_smul]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [tmul_add, smul_add]
  | tmul c m' => simp [TensorProduct.smul_tmul']

end Bialgebra

section Flat

variable {R C D L : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D] [AddCommGroup L] [Module R L] [Module.Flat R C]

/-- The inclusion `C □_D L → C ⊗ L` is a comodule map into the extended comodule: the coinduced
coaction is the restriction of `assoc ∘ (Δ ⊗ 1)`.
Catalogue: ht-def-coinduced-comodule. -/
theorem coinducedComodule_coact (Q : LeftComodule R D L) (π : C →ₗc[R] D)
    (x : Q.coinduced π) : (Q.coinduced π).subtype.lTensor C ((Q.coinducedComodule π).coact x) =
      TensorProduct.assoc R C C L (comul.rTensor L x) :=
  LinearMap.lTensor_eqLocus_subtype_tensoreqLocusEquiv_symm R C _ _ _

/-- In `(Γ//Γ)_* = Γ_* □_{Γ_*} k` the unit `g ⊗ 1` is primitive for the coinduced coaction.
Catalogue: ht-not-the-dual-quotient-comodule. -/
theorem groupLike_tmul_one_mem_primitives_coinducedComodule (g : GroupLike R C) :
    (⟨(g : C) ⊗ₜ[R] (1 : R), groupLike_tmul_one_mem_dualQuotient_id g⟩ :
      (LeftComodule.trivial R g).coinduced (CoalgHom.id R C)) ∈
      ((LeftComodule.trivial R g).coinducedComodule (CoalgHom.id R C)).primitives g := by
  let K := (LeftComodule.trivial R g).coinduced (CoalgHom.id R C)
  show ((LeftComodule.trivial R g).coinducedComodule (CoalgHom.id R C)).coact
    ⟨(g : C) ⊗ₜ[R] (1 : R), _⟩ = (g : C) ⊗ₜ ⟨(g : C) ⊗ₜ[R] (1 : R), _⟩
  apply Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
  rw [coinducedComodule_coact]
  simp [g.isGroupLikeElem_val.comul_eq_tmul_self, K]

end Flat

section Ring

/-- The regular comodule `C` is injective: it is the extended comodule `C ⊗ k`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem self_isInjective {R C : Type u} [CommRing R] [AddCommGroup C] [Module R C]
    [Coalgebra R C] : (LeftComodule.self R C).IsInjective := by
  refine ⟨R, inferInstance, inferInstance, (TensorProduct.rid R C).symm.toLinearMap,
    (TensorProduct.rid R C).toLinearMap, ?_, ?_, ?_⟩
  · ext c
    simp
  · ext c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      LinearMap.rTensor_tmul, LeftComodule.self]
    induction comul (R := R) c using TensorProduct.induction_on <;> simp_all [add_tmul]
  · refine TensorProduct.ext' fun c r ↦ ?_
    simp only [LeftComodule.self, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.rTensor_tmul, TensorProduct.rid_tmul, map_smul]
    induction comul (R := R) c using TensorProduct.induction_on <;> simp_all [add_tmul]

/-- The extended left `C`-comodule `C ⊗ V`, coaction `assoc ∘ (Δ ⊗ 1)`. -/
def extended (R C V : Type*) [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup V] [Module R V] : LeftComodule R C (C ⊗[R] V) where
  coact := TensorProduct.assoc R C C V ∘ₗ comul.rTensor V
  coassoc := by
    refine TensorProduct.ext' fun c v ↦ ?_
    let Ψ : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] (C ⊗[R] (C ⊗[R] V)) :=
      (((TensorProduct.mk R C V).flip v).lTensor C).lTensor C
    have hL (u : C ⊗[R] C) : TensorProduct.assoc R C C (C ⊗[R] V)
        (comul.rTensor (C ⊗[R] V) (TensorProduct.assoc R C C V (u ⊗ₜ v))) =
        Ψ (TensorProduct.assoc R C C C (comul.rTensor C u)) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all [add_tmul]
      | tmul a b =>
        simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, Ψ]
        induction comul (R := R) a using TensorProduct.induction_on <;> simp_all [add_tmul]
    have hR (u : C ⊗[R] C) : (TensorProduct.assoc R C C V ∘ₗ comul.rTensor V).lTensor C
        (TensorProduct.assoc R C C V (u ⊗ₜ v)) = Ψ (comul.lTensor C u) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all [add_tmul]
      | tmul a b =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, LinearEquiv.coe_coe, Ψ]
        congr 1
        induction comul (R := R) b using TensorProduct.induction_on <;> simp_all [add_tmul]
    have h := congrArg Ψ (LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := C)) c)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
    simp only [LinearMap.rTensor_tmul]
    rw [hL, hR, h]
  counit_coact := by
    refine TensorProduct.ext' fun c v ↦ ?_
    have key (u : C ⊗[R] C) : TensorProduct.lid R (C ⊗[R] V) (counit.rTensor (C ⊗[R] V)
        (TensorProduct.assoc R C C V (u ⊗ₜ v))) =
        TensorProduct.lid R C (counit.rTensor C u) ⊗ₜ v := by
      induction u using TensorProduct.induction_on <;> simp_all [add_tmul, smul_tmul']
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      LinearMap.id_apply]
    rw [key, Coalgebra.rTensor_counit_comul]
    simp

/-- The extended comodule `C ⊗ V` (coaction `assoc ∘ (Δ ⊗ 1)`) is injective, for every `V`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem extended_isInjective {R C V : Type u} [CommRing R] [AddCommGroup C] [Module R C]
    [Coalgebra R C] [AddCommGroup V] [Module R V] : (extended R C V).IsInjective := by
  refine ⟨V, inferInstance, inferInstance, LinearMap.id, LinearMap.id, rfl, ?_, ?_⟩
  · rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]
    rfl
  · rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]
    rfl

variable {R C : Type*} {N : Type w} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup N] [Module R N] {Q : LeftComodule R C N}

/-- The coaugmentation of an injective resolution carries primitives of `N` to primitives.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem ι_mem_primitives (I : Q.InjectiveResolution) (g : GroupLike R C) {x : N}
    (hx : x ∈ Q.primitives g) : I.ι x ∈ (I.comod 0).primitives g := by
  have h0 : (I.comod 0).coact ∘ₗ I.ι = I.ι.lTensor C ∘ₗ Q.coact := I.ι_mem_hom
  have hx' : Q.coact x = (g : C) ⊗ₜ x := hx
  have h := LinearMap.congr_fun h0 x
  simp only [LinearMap.comp_apply] at h
  show (I.comod 0).coact (I.ι x) = (g : C) ⊗ₜ I.ι x
  rw [h, hx', LinearMap.lTensor_tmul]

/-- Exactness at `X⁰`: `d⁰ ∘ ι = 0`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem d_zero_ι (I : Q.InjectiveResolution) (x : N) : (I.X.d 0 1).hom (I.ι x) = 0 := by
  have : I.ι x ∈ LinearMap.ker (I.X.d 0 1).hom := I.exact_zero ▸ LinearMap.mem_range_self _ x
  exact this

/-- `H⁰` of a cochain complex of modules indexed by `ℕ` is the kernel of `d⁰`. -/
noncomputable def homologyZeroEquiv (K : CochainComplex (ModuleCat.{w} R) ℕ) :
    K.homology 0 ≃ₗ[R] LinearMap.ker (K.d 0 1).hom :=
  (K.isoHomologyπ₀.symm ≪≫ K.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (K.sc' 0 0 1).moduleCatCyclesIso).toLinearEquiv

/-- `Cotor⁰_C(M, N) ≅ (M □_C X⁰) ∩ ker (1 ⊗ d⁰)`: the degree-`0` cocycles of `M □_C X^•`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem cotor_zero_equiv_cocycles {M : Type*} [AddCommGroup M] [Module R M]
    (P : RightComodule R C M) (I : Q.InjectiveResolution) :
    Nonempty (P.Cotor I 0 ≃ₗ[R]
      ↥(P.cotensor (I.comod 0) ⊓ LinearMap.ker ((I.X.d 0 1).hom.lTensor M))) :=
  ⟨(homologyZeroEquiv _).trans
    { toFun := fun y ↦
        let y' : P.cotensor (I.comod 0) := y.1
        ⟨y'.1, y'.2, congrArg Subtype.val y.2⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }⟩

/-- `Ext⁰_C(L, N) ≅ Hom_C(L, X⁰) ∩ ker (d⁰ ∘ −)`: the degree-`0` cocycles of `Hom_C(L, X^•)`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem ext_zero_equiv_cocycles {L : Type*} [AddCommGroup L] [Module R L]
    (P : LeftComodule R C L) (I : Q.InjectiveResolution) :
    Nonempty (P.Ext I 0 ≃ₗ[R] ↥(P.hom (I.comod 0) ⊓
      LinearMap.ker (LinearMap.llcomp R L (I.X.X 0) (I.X.X 1) (I.X.d 0 1).hom))) :=
  ⟨(homologyZeroEquiv _).trans
    { toFun := fun y ↦
        let y' : P.hom (I.comod 0) := y.1
        ⟨y'.1, y'.2, congrArg Subtype.val y.2⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }⟩

/-- Degree-`0` cocycles of `k □_C X^•`: `1 ⊗ x` is one iff `x ∈ P(X⁰)` and `d⁰ x = 0`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem one_tmul_mem_cotensor_inf_ker_iff (I : Q.InjectiveResolution) (g : GroupLike R C)
    (x : I.X.X 0) : (1 : R) ⊗ₜ[R] x ∈ (RightComodule.trivial R g).cotensor (I.comod 0) ⊓
      LinearMap.ker ((I.X.d 0 1).hom.lTensor R) ↔
      x ∈ (I.comod 0).primitives g ∧ (I.X.d 0 1).hom x = 0 := by
  have key (y : I.X.X 1) : (1 : R) ⊗ₜ[R] y = 0 ↔ y = 0 :=
    ⟨fun h ↦ by simpa using congrArg (TensorProduct.lid R _) h, fun h ↦ by rw [h, tmul_zero]⟩
  rw [Submodule.mem_inf, one_tmul_mem_cotensor_trivial_iff, LinearMap.mem_ker,
    LinearMap.lTensor_tmul, key]

/-- Test, first step: `Cotor⁰_C(k, N) ≅ P(X⁰) ∩ ker d⁰`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem cotor_zero_trivial (I : Q.InjectiveResolution) (g : GroupLike R C) :
    Nonempty ((RightComodule.trivial R g).Cotor I 0 ≃ₗ[R]
      ↥((I.comod 0).primitives g ⊓ LinearMap.ker (I.X.d 0 1).hom)) := by
  obtain ⟨e₀⟩ := cotor_zero_equiv_cocycles (RightComodule.trivial R g) I
  refine ⟨e₀.trans (((TensorProduct.lid R _).submoduleMap _).trans (LinearEquiv.ofEq _ _ ?_))⟩
  ext x
  rw [Submodule.mem_map_equiv, TensorProduct.lid_symm_apply, one_tmul_mem_cotensor_inf_ker_iff]
  exact Iff.rfl

/-- Degree-`0` cocycles of `Hom_C(k, X^•)`: `f` is one iff `f 1 ∈ P(X⁰)` and `d⁰ (f 1) = 0`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem mem_hom_inf_ker_iff (I : Q.InjectiveResolution) (g : GroupLike R C)
    (f : R →ₗ[R] I.X.X 0) : f ∈ (LeftComodule.trivial R g).hom (I.comod 0) ⊓
      LinearMap.ker (LinearMap.llcomp R R (I.X.X 0) (I.X.X 1) (I.X.d 0 1).hom) ↔
      f 1 ∈ (I.comod 0).primitives g ∧ (I.X.d 0 1).hom (f 1) = 0 := by
  rw [Submodule.mem_inf, mem_hom_trivial_iff, LinearMap.mem_ker]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using LinearMap.congr_fun h 1
  · exact LinearMap.ext_ring (by simpa using h)

/-- Test, first step: `Ext⁰_C(k, N) ≅ P(X⁰) ∩ ker d⁰`, matching `Cotor⁰_C(k, N)`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem ext_zero_trivial (I : Q.InjectiveResolution) (g : GroupLike R C) :
    Nonempty ((LeftComodule.trivial R g).Ext I 0 ≃ₗ[R]
      ↥((I.comod 0).primitives g ⊓ LinearMap.ker (I.X.d 0 1).hom)) := by
  obtain ⟨e₀⟩ := ext_zero_equiv_cocycles (LeftComodule.trivial R g) I
  let e := LinearMap.ringLmapEquivSelf R R (I.X.X 0)
  refine ⟨e₀.trans ((e.submoduleMap _).trans (LinearEquiv.ofEq _ _ ?_))⟩
  ext x
  have he : (e.symm x) 1 = x := e.apply_symm_apply x
  rw [Submodule.mem_map_equiv, mem_hom_inf_ker_iff, he]
  exact Iff.rfl

/-- For `C` flat, the coaugmentation identifies `P_C(N)` with `P(X⁰) ∩ ker d⁰`. -/
noncomputable def primitivesEquiv [Module.Flat R C] (I : Q.InjectiveResolution)
    (g : GroupLike R C) :
    Q.primitives g ≃ₗ[R] ↥((I.comod 0).primitives g ⊓ LinearMap.ker (I.X.d 0 1).hom) :=
  LinearEquiv.ofBijective (I.ι.restrict fun x hx ↦
    Submodule.mem_inf.2 ⟨ι_mem_primitives I g hx, d_zero_ι I x⟩)
    ⟨fun a b h ↦ Subtype.ext (I.ι_injective (congrArg Subtype.val h)), fun ⟨y, hyP, hyd⟩ ↦ by
      obtain ⟨x, rfl⟩ : y ∈ LinearMap.range I.ι := I.exact_zero ▸ hyd
      refine ⟨⟨x, ?_⟩, rfl⟩
      have h0 : (I.comod 0).coact ∘ₗ I.ι = I.ι.lTensor C ∘ₗ Q.coact := I.ι_mem_hom
      have hyP' : (I.comod 0).coact (I.ι x) = (g : C) ⊗ₜ I.ι x := hyP
      show Q.coact x = (g : C) ⊗ₜ x
      apply Module.Flat.lTensor_preserves_injective_linearMap I.ι I.ι_injective
      rw [← LinearMap.comp_apply, ← h0, LinearMap.comp_apply, hyP', LinearMap.lTensor_tmul]⟩

/-- For `C` flat over `R` (e.g. over a field), `Cotor⁰_C(k, N) ≅ P_C(N)`.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
theorem cotor_zero_trivial_equiv_primitives [Module.Flat R C] (I : Q.InjectiveResolution)
    (g : GroupLike R C) :
    Nonempty ((RightComodule.trivial R g).Cotor I 0 ≃ₗ[R] Q.primitives g) :=
  let ⟨e⟩ := cotor_zero_trivial I g
  ⟨e.trans (primitivesEquiv I g).symm⟩

end Ring

/-- Non-example: two different group-likes of `ℚ[ℤˣ]` give trivial comodules on `ℚ` with no
nonzero map between them. -/
theorem hom_trivial_eq_bot {g h : GroupLike ℚ (MonoidAlgebra ℚ ℤˣ)} (hgh : g ≠ h) :
    (LeftComodule.trivial ℚ g).hom (LeftComodule.trivial ℚ h) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  have h1 : (h : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] f 1 = (g : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] f 1 :=
    LinearMap.congr_fun (hf : (LeftComodule.trivial ℚ h).coact ∘ₗ f =
      f.lTensor _ ∘ₗ (LeftComodule.trivial ℚ g).coact) 1
  have h2 := congrArg (TensorProduct.rid ℚ (MonoidAlgebra ℚ ℤˣ)) h1
  simp only [TensorProduct.rid_tmul] at h2
  apply LinearMap.ext_ring
  by_contra hf1
  exact hgh (GroupLike.ext (smul_right_injective _ hf1 h2)).symm

section Independence

variable {R C : Type*} {N : Type w} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup N] [Module R N] {Q : LeftComodule R C N}

/-- `Cotor` does not depend on the injective resolution, over any commutative ring. -/
theorem cotor_iso_of_resolutions {M : Type*} [AddCommGroup M] [Module R M]
    (P : RightComodule R C M) (I I' : Q.InjectiveResolution) (s : ℕ) :
    Nonempty (P.Cotor I s ≅ P.Cotor I' s) :=
  AdditionalLemmas.nonempty_cotor_iso P I I' s

/-- `Ext` does not depend on the injective resolution, over any commutative ring. -/
theorem ext_iso_of_resolutions {L : Type*} [AddCommGroup L] [Module R L]
    (P : LeftComodule R C L) (I I' : Q.InjectiveResolution) (s : ℕ) :
    Nonempty (P.Ext I s ≅ P.Ext I' s) :=
  AdditionalLemmas.nonempty_ext_iso P I I' s

/-- The zero comodule. -/
def zeroComodule (R C : Type*) [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] :
    LeftComodule R C PUnit.{w + 1} where
  coact := 0
  coassoc := Subsingleton.elim _ _
  counit_coact := Subsingleton.elim _ _

/-- The zero comodule is injective. -/
theorem zeroComodule_isInjective : (zeroComodule.{w} R C).IsInjective :=
  ⟨PUnit, inferInstance, inferInstance, 0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _, by
    rw [LinearMap.comp_zero, LinearMap.lTensor_zero, LinearMap.zero_comp]⟩

/-- The terms `N, 0, 0, …`. -/
def pointTerm (R : Type*) (N : Type w) [CommRing R] [AddCommGroup N] [Module R N] :
    ℕ → ModuleCat.{w} R
  | 0 => ModuleCat.of R N
  | _ + 1 => ModuleCat.of R PUnit

/-- An injective comodule `N` has the injective resolution `N → N → 0 → 0 → ⋯` (example). -/
def pointResolution (hQ : Q.IsInjective) : Q.InjectiveResolution where
  X := { X := pointTerm R N, d := fun _ _ => 0 }
  comod
    | 0 => Q
    | _ + 1 => zeroComodule R C
  ι := LinearMap.id
  ι_mem_hom := by
    change Q.coact ∘ₗ LinearMap.id = LinearMap.id.lTensor C ∘ₗ Q.coact
    rw [LinearMap.lTensor_id, LinearMap.comp_id, LinearMap.id_comp]
  d_mem_hom _ := zero_mem _
  injective
    | 0 => hQ
    | _ + 1 => zeroComodule_isInjective
  ι_injective := Function.injective_id
  exact_zero := LinearMap.ker_zero.trans LinearMap.range_id.symm
  exact _ := Subsingleton.elim (α := Submodule R PUnit) _ _
  split _ := ⟨0, LinearMap.zero_comp _⟩

/-- The higher groups `Ext` of an injective comodule are zero. -/
theorem ext_succ_isZero_of_isInjective (hQ : Q.IsInjective) {L : Type*} [AddCommGroup L]
    [Module R L] (P : LeftComodule R C L) (I : Q.InjectiveResolution) (s : ℕ) :
    Limits.IsZero (P.Ext I (s + 1)) := by
  obtain ⟨e⟩ := ext_iso_of_resolutions P I (pointResolution hQ) (s + 1)
  refine Limits.IsZero.of_iso ?_ e
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  have : Subsingleton (P.hom (zeroComodule.{w} R C)) := inferInstance
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (P.hom (zeroComodule.{w} R C)))

/-- The higher groups `Cotor` of an injective comodule are zero. -/
theorem cotor_succ_isZero_of_isInjective (hQ : Q.IsInjective) {M : Type*} [AddCommGroup M]
    [Module R M] (P : RightComodule R C M) (I : Q.InjectiveResolution) (s : ℕ) :
    Limits.IsZero (P.Cotor I (s + 1)) := by
  obtain ⟨e⟩ := cotor_iso_of_resolutions P I (pointResolution hQ) (s + 1)
  refine Limits.IsZero.of_iso ?_ e
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  have : Subsingleton (P.cotensor (zeroComodule.{w} R C)) := inferInstance
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (P.cotensor (zeroComodule.{w} R C)))

end Independence

end ComoduleCotensorSanity

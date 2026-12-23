import Canon.Lemmas.Comodule.Resolution.Splitting
import Canon.RingTheory.Coalgebra.Comodule.Hom
import Canon.RingTheory.HopfAlgebra.Comodule.Cocenter
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Flat.Equalizer

noncomputable section

open Coalgebra TensorProduct CategoryTheory

universe w

section Comodule

variable {R C D L N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D] [AddCommMonoid L] [Module R L]
  [AddCommMonoid N] [Module R N]

variable (N) in
/-- The trivial left `C`-comodule on `N` along a group-like `g`: `ν(x) = g ⊗ x`.
See more: bruner-rognes-ass-tmf, Definition 2.4.
Catalogue: ht-def-cotensor-product. -/
def LeftComodule.trivial (g : GroupLike R C) : LeftComodule R C N where
  coact := TensorProduct.mk R C N g
  coassoc := by ext x; simp [g.isGroupLikeElem_val.comul_eq_tmul_self]
  counit_coact := by ext x; simp [g.isGroupLikeElem_val.counit_eq_one]

variable (N) in
/-- The trivial right `C`-comodule on `N` along a group-like `g`: `ν(x) = x ⊗ g`.
See more: bruner-rognes-ass-tmf, Definition 2.4.
Catalogue: ht-def-cotensor-product. -/
def RightComodule.trivial (g : GroupLike R C) : RightComodule R C N where
  coact := (TensorProduct.mk R N C).flip g
  coassoc := by ext x; simp [g.isGroupLikeElem_val.comul_eq_tmul_self]
  coact_counit := by ext x; simp [g.isGroupLikeElem_val.counit_eq_one]

/-- The comodule primitives `P_C(N) = {x ∈ N | ν(x) = g ⊗ x}` (Bruner–Rognes: `g = 1`).
See more: bruner-rognes-ass-tmf, Definition 2.4.
Catalogue: ht-def-cotensor-product. -/
def LeftComodule.primitives (Q : LeftComodule R C N) (g : GroupLike R C) : Submodule R N :=
  LinearMap.eqLocus Q.coact (TensorProduct.mk R C N g)

/-- The corestriction of a left `C`-comodule along a coalgebra map `π : C → D`: coaction
`(π ⊗ 1) ∘ ν`.
See more: bruner-rognes-ass-tmf, p. 101, prose (before Proposition 2.10).
Catalogue: ht-not-the-dual-quotient-comodule. -/
def LeftComodule.corestrict (Q : LeftComodule R C N) (π : C →ₗc[R] D) : LeftComodule R D N where
  coact := (π : C →ₗ[R] D).rTensor N ∘ₗ Q.coact
  coassoc := by
    let H := TensorProduct.map (π : C →ₗ[R] D) ((π : C →ₗ[R] D).rTensor N)
    have hπ (c : C) : comul ((π : C →ₗ[R] D) c) = map (π : C →ₗ[R] D) π (comul c) := by simp
    have h₁ (x : C ⊗[R] N) : TensorProduct.assoc R D D N ((comul (R := R) (A := D)).rTensor N
        ((π : C →ₗ[R] D).rTensor N x)) = H (TensorProduct.assoc R C C N (comul.rTensor N x)) := by
      refine x.induction_on (by simp) (fun c n ↦ ?_) (fun x y hx hy ↦ by simp_all)
      simp only [LinearMap.rTensor_tmul]; rw [hπ]
      induction comul (R := R) c using TensorProduct.induction_on <;> simp_all [H, add_tmul]
    have h₂ (x : C ⊗[R] N) : ((π : C →ₗ[R] D).rTensor N ∘ₗ Q.coact).lTensor D
        ((π : C →ₗ[R] D).rTensor N x) = H (Q.coact.lTensor C x) := by
      induction x using TensorProduct.induction_on <;> simp_all [H]
    ext n
    have hc := LinearMap.congr_fun Q.coassoc n
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc ⊢
    rw [h₁, h₂, hc]
  counit_coact := by
    ext n
    simp only [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, CoalgHomClass.counit_comp]
    exact LinearMap.congr_fun Q.counit_coact n

/-- The corestriction of a right `C`-comodule along a coalgebra map `π : C → D`: coaction
`(1 ⊗ π) ∘ ν`; for `Γ_*` itself, the right `Λ_*`-coaction on `Γ_*`.
See more: bruner-rognes-ass-tmf, p. 101, prose (before Lemma 2.8).
Catalogue: ht-def-coinduced-comodule. -/
def RightComodule.corestrict (P : RightComodule R C N) (π : C →ₗc[R] D) : RightComodule R D N where
  coact := (π : C →ₗ[R] D).lTensor N ∘ₗ P.coact
  coassoc := by
    let H := (TensorProduct.map (π : C →ₗ[R] D) (π : C →ₗ[R] D)).lTensor N
    have hA (x : N ⊗[R] C) : (comul (R := R) (A := D)).lTensor N ((π : C →ₗ[R] D).lTensor N x) =
        H (comul.lTensor N x) := by
      induction x using TensorProduct.induction_on <;> simp_all [H]
    have hB (x : N ⊗[R] C) : TensorProduct.assoc R N D D
        (((π : C →ₗ[R] D).lTensor N ∘ₗ P.coact).rTensor D ((π : C →ₗ[R] D).lTensor N x)) =
        H (TensorProduct.assoc R N C C (P.coact.rTensor C x)) := by
      refine x.induction_on (by simp) (fun n c ↦ ?_) (fun x y hx hy ↦ by simp_all)
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
      induction P.coact n using TensorProduct.induction_on <;> simp_all [H, add_tmul]
    ext n
    have hc := LinearMap.congr_fun P.coassoc n
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc ⊢
    rw [hB, hA, hc]
  coact_counit := by
    ext n
    simp only [LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply, CoalgHomClass.counit_comp]
    exact LinearMap.congr_fun P.coact_counit n

/-- The coinduced comodule `C □_D L` along a coalgebra map `π : C → D` (`Λ_*` a quotient of `Γ_*`):
the equaliser in `C ⊗ L` of `ν ⊗ 1` (right coaction `(1 ⊗ π) ∘ Δ` on `C`) and `1 ⊗ ν`.
See more: bruner-rognes-ass-tmf, p. 101, prose (before Lemma 2.8).
Catalogue: ht-def-coinduced-comodule. -/
def LeftComodule.coinduced (Q : LeftComodule R D L) (π : C →ₗc[R] D) : Submodule R (C ⊗[R] L) :=
  ((RightComodule.self R C).corestrict π).cotensor Q

/-- `(Γ//Λ)_* = Γ_* □_{Λ_*} k ⊆ Γ_* ⊗ k`, `k` the trivial `D`-comodule along `g` (`g = 1`).
See more: bruner-rognes-ass-tmf, p. 101, prose (before Proposition 2.10).
Catalogue: ht-not-the-dual-quotient-comodule. -/
def CoalgHom.dualQuotient (π : C →ₗc[R] D) (g : GroupLike R D) : Submodule R (C ⊗[R] R) :=
  (LeftComodule.trivial R g).coinduced π

end Comodule

section Bialgebra

variable {R C M N : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N]

/-- The diagonal left `C`-comodule `M ⊗ N` over a bialgebra `C`: coaction
`m ⊗ n ↦ m₋₁ n₋₁ ⊗ m₀ ⊗ n₀`, i.e. `(μ ⊗ 1) ∘ (middle swap) ∘ (ν_M ⊗ ν_N)`; for `(Γ//Λ)_* ⊗ M`.
See more: bruner-rognes-ass-tmf, p. 101, prose (before Proposition 2.10).
Catalogue: ht-not-the-dual-quotient-comodule. -/
def LeftComodule.tensor (P : LeftComodule R C M) (Q : LeftComodule R C N) :
    LeftComodule R C (M ⊗[R] N) :=
  let B : (C ⊗[R] M) ⊗[R] (C ⊗[R] N) →ₗ[R] C ⊗[R] (M ⊗[R] N) :=
    (LinearMap.mul' R C).rTensor (M ⊗[R] N) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R C M C N).toLinearMap
  have hB (c d : C) (m : M) (n : N) : B ((c ⊗ₜ m) ⊗ₜ (d ⊗ₜ n)) = (c * d) ⊗ₜ (m ⊗ₜ n) := by
    simp [B]
  { coact := B ∘ₗ TensorProduct.map P.coact Q.coact
    coassoc := by
      let Φ : (C ⊗[R] (C ⊗[R] M)) ⊗[R] (C ⊗[R] (C ⊗[R] N)) →ₗ[R]
          C ⊗[R] (C ⊗[R] (M ⊗[R] N)) :=
        TensorProduct.map (LinearMap.mul' R C) B ∘ₗ
          (TensorProduct.tensorTensorTensorComm R C (C ⊗[R] M) C (C ⊗[R] N)).toLinearMap
      have hΦ (a b a' b' : C) (m : M) (n : N) :
          Φ ((a ⊗ₜ (b ⊗ₜ m)) ⊗ₜ (a' ⊗ₜ (b' ⊗ₜ n))) = (a * a') ⊗ₜ ((b * b') ⊗ₜ (m ⊗ₜ n)) := by
        simp [Φ, hB]
      have hA (x : C ⊗[R] M) (y : C ⊗[R] N) : TensorProduct.assoc R C C (M ⊗[R] N)
          (comul.rTensor (M ⊗[R] N) (B (x ⊗ₜ y))) =
          Φ (TensorProduct.assoc R C C M (comul.rTensor M x) ⊗ₜ
            TensorProduct.assoc R C C N (comul.rTensor N y)) := by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x x' hx hx' => simp_all [add_tmul]
        | tmul c m =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y y' hy hy' => simp_all [tmul_add]
          | tmul d n =>
            simp only [hB, LinearMap.rTensor_tmul, Bialgebra.comul_mul]
            induction comul (R := R) c using TensorProduct.induction_on with
            | zero => simp
            | add u u' hu hu' => simp_all [add_tmul, add_mul]
            | tmul a b =>
              induction comul (R := R) d using TensorProduct.induction_on with
              | zero => simp
              | add v v' hv hv' => simp_all [add_tmul, tmul_add, mul_add]
              | tmul a' b' => simp [hΦ]
      have hC (x : C ⊗[R] M) (y : C ⊗[R] N) :
          (B ∘ₗ TensorProduct.map P.coact Q.coact).lTensor C (B (x ⊗ₜ y)) =
          Φ (P.coact.lTensor C x ⊗ₜ Q.coact.lTensor C y) := by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x x' hx hx' => simp_all [add_tmul]
        | tmul c m =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y y' hy hy' => simp_all [tmul_add]
          | tmul d n =>
            simp only [hB, LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul]
            induction P.coact m using TensorProduct.induction_on with
            | zero => simp
            | add u u' hu hu' => simp_all [add_tmul, tmul_add]
            | tmul a b =>
              induction Q.coact n using TensorProduct.induction_on with
              | zero => simp
              | add v v' hv hv' => simp_all [tmul_add]
              | tmul a' b' => simp [hΦ, hB]
      refine TensorProduct.ext' fun m n ↦ ?_
      have hm := LinearMap.congr_fun P.coassoc m
      have hn := LinearMap.congr_fun Q.coassoc n
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul] at hm hn ⊢
      rw [hA, hm, hn, hC]
    counit_coact := by
      have hE (x : C ⊗[R] M) (y : C ⊗[R] N) : TensorProduct.lid R (M ⊗[R] N)
          (counit.rTensor (M ⊗[R] N) (B (x ⊗ₜ y))) =
          TensorProduct.lid R M (counit.rTensor M x) ⊗ₜ
            TensorProduct.lid R N (counit.rTensor N y) := by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x x' hx hx' => simp_all [add_tmul]
        | tmul c m =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y y' hy hy' => simp_all [tmul_add]
          | tmul d n =>
            simp only [hB, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Bialgebra.counit_mul,
              mul_smul, smul_tmul']
            rw [smul_comm, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      refine TensorProduct.ext' fun m n ↦ ?_
      have hm := LinearMap.congr_fun P.counit_coact m
      have hn := LinearMap.congr_fun Q.counit_coact n
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        LinearMap.id_apply] at hm hn ⊢
      rw [hE, hm, hn] }

end Bialgebra

section Flat

variable {R C D L : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D] [AddCommGroup L] [Module R L]

/-- The coinduced left `C`-comodule `C □_D L` for `C` flat over `R` (e.g. over a field): the
extended coaction `assoc ∘ (Δ ⊗ 1)` on `C ⊗ L` restricted to `C □_D L`, which it carries into
`C ⊗ (C □_D L)` by `LinearMap.tensorEqLocusEquiv`. For a left `C`-comodule `M`,
`Γ_* □_{Λ_*} M` is `(M.corestrict π).coinducedComodule π`.
See more: bruner-rognes-ass-tmf, p. 101, prose (before Lemma 2.8 and before Proposition 2.10).
Catalogue: ht-def-coinduced-comodule, ht-not-the-dual-quotient-comodule. -/
def LeftComodule.coinducedComodule [Module.Flat R C] (Q : LeftComodule R D L)
    (π : C →ₗc[R] D) : LeftComodule R C (Q.coinduced π) :=
  let K := Q.coinduced π
  let κ : K →ₗ[R] C ⊗[R] K := (LinearMap.tensorEqLocusEquiv R C _ _).symm.toLinearMap ∘ₗ
    (TensorProduct.assoc R C C L ∘ₗ comul.rTensor L ∘ₗ (Q.coinduced π).subtype).codRestrict _
      (fun x ↦ by
        have hx : TensorProduct.assoc R C D L
            ((((RightComodule.self R C).corestrict π).coact).rTensor L x) =
            Q.coact.lTensor C x := x.2
        have hF (y : C ⊗[R] L) : ((TensorProduct.assoc R C D L ∘ₗ
            (((RightComodule.self R C).corestrict π).coact).rTensor L).lTensor C)
            (TensorProduct.assoc R C C L (comul.rTensor L y)) =
            TensorProduct.assoc R C C (D ⊗[R] L) (comul.rTensor (D ⊗[R] L)
              (TensorProduct.assoc R C D L
                ((((RightComodule.self R C).corestrict π).coact).rTensor L y))) := by
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y z hy hz => simp_all
          | tmul c l =>
            let Φ : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] (C ⊗[R] (D ⊗[R] L)) :=
              (((TensorProduct.mk R D L).flip l ∘ₗ (π : C →ₗ[R] D)).lTensor C).lTensor C
            have hL (u : C ⊗[R] C) : ((TensorProduct.assoc R C D L ∘ₗ
                (((RightComodule.self R C).corestrict π).coact).rTensor L).lTensor C)
                (TensorProduct.assoc R C C L (u ⊗ₜ l)) = Φ (comul.lTensor C u) := by
              induction u using TensorProduct.induction_on with
              | zero => simp
              | add y z hy hz => simp_all [add_tmul]
              | tmul a b =>
                have hin (v : C ⊗[R] C) : TensorProduct.assoc R C D L
                    ((π : C →ₗ[R] D).lTensor C v ⊗ₜ l) =
                    (((TensorProduct.mk R D L).flip l ∘ₗ (π : C →ₗ[R] D)).lTensor C) v := by
                  induction v using TensorProduct.induction_on <;> simp_all [add_tmul]
                have hρ : ((RightComodule.self R C).corestrict π).coact b =
                    (π : C →ₗ[R] D).lTensor C (comul b) := rfl
                simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
                  LinearMap.rTensor_tmul, LinearEquiv.coe_coe, hρ, hin, Φ]
            have hR (u : C ⊗[R] C) : TensorProduct.assoc R C C (D ⊗[R] L)
                (comul.rTensor (D ⊗[R] L) (TensorProduct.assoc R C D L
                  (((π : C →ₗ[R] D).lTensor C u) ⊗ₜ l))) =
                Φ (TensorProduct.assoc R C C C (comul.rTensor C u)) := by
              induction u using TensorProduct.induction_on with
              | zero => simp
              | add y z hy hz => simp_all [add_tmul]
              | tmul a b =>
                simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
                  LinearMap.rTensor_tmul, Φ]
                induction comul (R := R) a using TensorProduct.induction_on <;>
                  simp_all [add_tmul]
            have h := congrArg Φ (LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := C)) c)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
            simp only [LinearMap.rTensor_tmul]
            rw [hL, ← h, ← hR]
            simp [RightComodule.corestrict, RightComodule.self]
        have hG (y : C ⊗[R] L) : ((Q.coact.lTensor C).lTensor C)
            (TensorProduct.assoc R C C L (comul.rTensor L y)) =
            TensorProduct.assoc R C C (D ⊗[R] L) (comul.rTensor (D ⊗[R] L)
              (Q.coact.lTensor C y)) := by
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y z hy hz => simp_all
          | tmul c l =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
            induction comul (R := R) c using TensorProduct.induction_on <;> simp_all [add_tmul]
        simp only [LinearMap.mem_eqLocus, AlgebraTensorModule.coe_lTensor, LinearMap.comp_apply,
          Submodule.coe_subtype, LinearEquiv.coe_coe]
        rw [hF, hG, hx])
  have hκ (x : K) : K.subtype.lTensor C (κ x) =
      TensorProduct.assoc R C C L (comul.rTensor L x) :=
    LinearMap.lTensor_eqLocus_subtype_tensoreqLocusEquiv_symm R C _ _ _
  { coact := κ
    coassoc := by
      have hinj : Function.Injective ((K.subtype.lTensor C).lTensor C) :=
        Module.Flat.lTensor_preserves_injective_linearMap _
          (Module.Flat.lTensor_preserves_injective_linearMap _ K.injective_subtype)
      have n1 (y : C ⊗[R] K) : (K.subtype.lTensor C).lTensor C
          (TensorProduct.assoc R C C K (comul.rTensor K y)) =
          TensorProduct.assoc R C C (C ⊗[R] L) (comul.rTensor (C ⊗[R] L)
            (K.subtype.lTensor C y)) := by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp_all
        | tmul c k =>
          simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
          induction comul (R := R) c using TensorProduct.induction_on <;> simp_all [add_tmul]
      have n2 (y : C ⊗[R] K) : (K.subtype.lTensor C).lTensor C (κ.lTensor C y) =
          (TensorProduct.assoc R C C L ∘ₗ comul.rTensor L).lTensor C
            (K.subtype.lTensor C y) := by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp_all
        | tmul c k => simp [hκ]
      have n3 (y : C ⊗[R] L) : TensorProduct.assoc R C C (C ⊗[R] L) (comul.rTensor (C ⊗[R] L)
          (TensorProduct.assoc R C C L (comul.rTensor L y))) =
          (TensorProduct.assoc R C C L ∘ₗ comul.rTensor L).lTensor C
            (TensorProduct.assoc R C C L (comul.rTensor L y)) := by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp_all
        | tmul c l =>
          let Ψ : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] (C ⊗[R] (C ⊗[R] L)) :=
            (((TensorProduct.mk R C L).flip l).lTensor C).lTensor C
          have hL (u : C ⊗[R] C) : TensorProduct.assoc R C C (C ⊗[R] L)
              (comul.rTensor (C ⊗[R] L) (TensorProduct.assoc R C C L (u ⊗ₜ l))) =
              Ψ (TensorProduct.assoc R C C C (comul.rTensor C u)) := by
            induction u using TensorProduct.induction_on with
            | zero => simp
            | add y z hy hz => simp_all [add_tmul]
            | tmul a b =>
              simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, Ψ]
              induction comul (R := R) a using TensorProduct.induction_on <;>
                simp_all [add_tmul]
          have hR (u : C ⊗[R] C) : (TensorProduct.assoc R C C L ∘ₗ comul.rTensor L).lTensor C
              (TensorProduct.assoc R C C L (u ⊗ₜ l)) = Ψ (comul.lTensor C u) := by
            induction u using TensorProduct.induction_on with
            | zero => simp
            | add y z hy hz => simp_all [add_tmul]
            | tmul a b =>
              simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
                LinearMap.rTensor_tmul, LinearEquiv.coe_coe, Ψ]
              congr 1
              induction comul (R := R) b using TensorProduct.induction_on <;>
                simp_all [add_tmul]
          have h := congrArg Ψ (LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := C)) c)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
          simp only [LinearMap.rTensor_tmul]
          rw [hL, hR, h]
      ext x
      apply hinj
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [n1, n2, hκ, n3]
    counit_coact := by
      have m1 (y : C ⊗[R] K) : K.subtype (TensorProduct.lid R K (counit.rTensor K y)) =
          TensorProduct.lid R (C ⊗[R] L) (counit.rTensor (C ⊗[R] L) (K.subtype.lTensor C y)) := by
        induction y using TensorProduct.induction_on <;> simp_all
      have m2 (y : C ⊗[R] L) : TensorProduct.lid R (C ⊗[R] L) (counit.rTensor (C ⊗[R] L)
          (TensorProduct.assoc R C C L (comul.rTensor L y))) = y := by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp_all
        | tmul c l =>
          have key (u : C ⊗[R] C) : TensorProduct.lid R (C ⊗[R] L) (counit.rTensor (C ⊗[R] L)
              (TensorProduct.assoc R C C L (u ⊗ₜ l))) =
              TensorProduct.lid R C (counit.rTensor C u) ⊗ₜ l := by
            induction u using TensorProduct.induction_on <;> simp_all [add_tmul, smul_tmul']
          simp only [LinearMap.rTensor_tmul]
          rw [key, Coalgebra.rTensor_counit_comul]
          simp
      refine LinearMap.ext fun x ↦ K.injective_subtype ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      rw [m1, hκ, m2]
      rfl }

end Flat

section Cotor

variable {R C M L : Type*} {N : Type w} [CommRing R] [AddCommGroup C] [Module R C]
  [Coalgebra R C] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L] [AddCommGroup N]
  [Module R N]

/-- A left `C`-comodule is injective if it is a retract, by comodule maps `i`, `p`, of an extended
comodule `C ⊗ V` (coaction `Δ ⊗ 1`).
See more: bruner-rognes-ass-tmf, Definition 2.5.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
def LeftComodule.IsInjective (Q : LeftComodule R C N) : Prop :=
  ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module R V) (i : N →ₗ[R] C ⊗[R] V)
    (p : C ⊗[R] V →ₗ[R] N), p ∘ₗ i = LinearMap.id ∧
    TensorProduct.assoc R C C V ∘ₗ comul.rTensor V ∘ₗ i = i.lTensor C ∘ₗ Q.coact ∧
    Q.coact ∘ₗ p = p.lTensor C ∘ₗ TensorProduct.assoc R C C V ∘ₗ comul.rTensor V

/-- An injective resolution `0 → N → X^0 → X^1 → ⋯` of a left `C`-comodule by injective
comodules and comodule maps, exact at every spot and split as a sequence of `R`-modules.  In the
source `R` is a field, and then every exact sequence splits.  Over other rings this is asked for,
since the groups `Cotor` and `Ext` would otherwise depend on the resolution.
See more: bruner-rognes-ass-tmf, Definition 2.5.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
structure LeftComodule.InjectiveResolution (Q : LeftComodule R C N) where
  /-- The complex `X^0 → X^1 → ⋯` of underlying modules. -/
  X : CochainComplex (ModuleCat.{w} R) ℕ
  /-- The comodule structure on `X^s`. -/
  comod : ∀ s, LeftComodule R C (X.X s)
  /-- The coaugmentation `N → X^0`. -/
  ι : N →ₗ[R] X.X 0
  ι_mem_hom : ι ∈ Q.hom (comod 0)
  d_mem_hom : ∀ s, (X.d s (s + 1)).hom ∈ (comod s).hom (comod (s + 1))
  injective : ∀ s, (comod s).IsInjective
  ι_injective : Function.Injective ι
  exact_zero : LinearMap.ker (X.d 0 1).hom = LinearMap.range ι
  exact : ∀ s, LinearMap.ker (X.d (s + 1) (s + 2)).hom = LinearMap.range (X.d s (s + 1)).hom
  /-- The sequence splits over `R`: each differential `d` has a linear map `h` backwards with
  `d ∘ h ∘ d = d`.  The default proof covers fields and the cobar resolution. -/
  split : ∀ s, ∃ h : X.X (s + 1) →ₗ[R] X.X s,
      (X.d s (s + 1)).hom ∘ₗ h ∘ₗ (X.d s (s + 1)).hom = (X.d s (s + 1)).hom := by
    first
    | exact fun _ => AdditionalLemmas.exists_comp_comp_eq _
    | exact AdditionalLemmas.exists_comp_comp_eq_of_cobar _ rfl fun _ => rfl

/-- The cochain complex `M □_C X^•` of `R`-modules for an injective resolution `X^•`: the
differentials `1 ⊗ d` restricted to the cotensor products (they preserve them, `d` being a
comodule map).
See more: bruner-rognes-ass-tmf, Definition 2.5.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
def RightComodule.cotensorComplex (P : RightComodule R C M) {Q : LeftComodule R C N}
    (I : Q.InjectiveResolution) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun s ↦ ModuleCat.of R (P.cotensor (I.comod s)))
    (fun s ↦ ModuleCat.ofHom (((I.X.d s (s + 1)).hom.lTensor M).restrict fun x hx ↦ by
      have hd : (I.comod (s + 1)).coact ∘ₗ (I.X.d s (s + 1)).hom =
          (I.X.d s (s + 1)).hom.lTensor C ∘ₗ (I.comod s).coact := I.d_mem_hom s
      have hx' : TensorProduct.assoc R M C _ (P.coact.rTensor _ x) =
          (I.comod s).coact.lTensor M x := hx
      have hn (y : M ⊗[R] I.X.X s) : TensorProduct.assoc R M C _
          (P.coact.rTensor _ ((I.X.d s (s + 1)).hom.lTensor M y)) =
          ((I.X.d s (s + 1)).hom.lTensor C).lTensor M
            (TensorProduct.assoc R M C _ (P.coact.rTensor _ y)) := by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp_all
        | tmul m y =>
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
          induction P.coact m using TensorProduct.induction_on <;> simp_all [add_tmul]
      show TensorProduct.assoc R M C _ (P.coact.rTensor _ ((I.X.d s (s + 1)).hom.lTensor M x)) =
        (I.comod (s + 1)).coact.lTensor M ((I.X.d s (s + 1)).hom.lTensor M x)
      rw [hn, hx', ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        ← LinearMap.lTensor_comp, hd]))
    (fun s ↦ by
      ext x
      have h := congrArg ModuleCat.Hom.hom (I.X.d_comp_d s (s + 1) (s + 1 + 1))
      simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
      simp [LinearMap.restrict_apply, ← LinearMap.lTensor_comp_apply, h])

/-- The cochain complex `Hom_C(L, X^•)` of `R`-modules for an injective resolution `X^•`: the
differentials `d ∘ −` restricted to the comodule maps.
See more: bruner-rognes-ass-tmf, Definition 2.5.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
def LeftComodule.homComplex (P : LeftComodule R C L) {Q : LeftComodule R C N}
    (I : Q.InjectiveResolution) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun s ↦ ModuleCat.of R (P.hom (I.comod s)))
    (fun s ↦ ModuleCat.ofHom
      ((LinearMap.llcomp R L (I.X.X s) (I.X.X (s + 1)) (I.X.d s (s + 1)).hom).restrict
        fun f hf ↦ by
          have hd : (I.comod (s + 1)).coact ∘ₗ (I.X.d s (s + 1)).hom =
              (I.X.d s (s + 1)).hom.lTensor C ∘ₗ (I.comod s).coact := I.d_mem_hom s
          have hf' : (I.comod s).coact ∘ₗ f = f.lTensor C ∘ₗ P.coact := hf
          show (I.comod (s + 1)).coact ∘ₗ ((I.X.d s (s + 1)).hom ∘ₗ f) =
            ((I.X.d s (s + 1)).hom ∘ₗ f).lTensor C ∘ₗ P.coact
          rw [← LinearMap.comp_assoc, hd, LinearMap.comp_assoc, hf', LinearMap.lTensor_comp,
            LinearMap.comp_assoc]))
    (fun s ↦ by
      ext f x
      have h := congrArg ModuleCat.Hom.hom (I.X.d_comp_d s (s + 1) (s + 1 + 1))
      simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
      simpa [LinearMap.restrict_apply] using LinearMap.congr_fun h (f.1 x))

/-- `Cotor^s_C(M, N)`: the cohomology of `M □_C X^•` for an injective resolution `X^•` of `N`.  Two
resolutions of `N` give isomorphic modules.
See more: bruner-rognes-ass-tmf, Definition 2.5.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
abbrev RightComodule.Cotor (P : RightComodule R C M) {Q : LeftComodule R C N}
    (I : Q.InjectiveResolution) (s : ℕ) : ModuleCat R :=
  (P.cotensorComplex I).homology s

/-- `Ext^s_C(L, N)`: the cohomology of `Hom_C(L, X^•)` for an injective resolution `X^•` of `N`.  Two
resolutions of `N` give isomorphic modules.
See more: bruner-rognes-ass-tmf, Definition 2.5.
Catalogue: ht-def-cotor-cotensor-product-derived-functor. -/
abbrev LeftComodule.Ext (P : LeftComodule R C L) {Q : LeftComodule R C N}
    (I : Q.InjectiveResolution) (s : ℕ) : ModuleCat R :=
  (P.homComplex I).homology s

end Cotor

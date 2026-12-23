import Canon.RingTheory.HopfAlgebra.Comodule.FusionCoefficient
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Rat
import Mathlib.GroupTheory.Perm.Fin

noncomputable section

open Coalgebra TensorProduct WithConv DirectSum CategoryTheory

section Tensor

/-- Over a monoid algebra `R[G]`, the tensor square of the regular comodule sends
`g ⊗ h` to `g ⊗ h ⊗ gh` (coefficients multiply in the order `E₁`, `E₂`).
Catalogue: qt-con-tensor-product-of-a-comodules. -/
theorem RightComodule.tensor_self_coact_single {R G : Type*} [CommSemiring R] [Monoid G]
    (g h : G) :
    ((RightComodule.self R (MonoidAlgebra R G)).tensor
        (RightComodule.self R (MonoidAlgebra R G))).coact
        (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single h 1) =
      (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single h 1) ⊗ₜ
        MonoidAlgebra.single (g * h) 1 := by
  have hg := (MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) g).comul_eq_tmul_self
  have hh := (MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) h).comul_eq_tmul_self
  simp [RightComodule.tensor, RightComodule.self, hg, hh, MonoidAlgebra.single_mul_single,
    -MonoidAlgebra.comul_single]

variable (k : Type*) {G : Type*} [Field k] [Monoid G]

/-- The one-dimensional `k[G]`-comodule `k_g`, coaction `c ↦ c ⊗ g`. -/
def gradeLine (g : G) : RightComodule k (MonoidAlgebra k G) k where
  coact := (TensorProduct.mk k k (MonoidAlgebra k G)).flip (MonoidAlgebra.single g 1)
  coassoc := by
    ext
    simp [(MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) g).comul_eq_tmul_self,
      -MonoidAlgebra.comul_single]
  coact_counit := by
    ext
    simp [(MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) g).counit_eq_one,
      -MonoidAlgebra.counit_single]

variable {k}

omit [Monoid G] in
/-- The coaction of `k_g`. -/
theorem gradeLine_coact (g : G) (c : k) :
    (gradeLine k g).coact c = c ⊗ₜ MonoidAlgebra.single g 1 := rfl

/-- `k_g ⊗_A k_h` is `k_{gh}`: every `v ∈ k ⊗ k` has coaction `v ↦ v ⊗ gh`.
Catalogue: qt-con-tensor-product-of-a-comodules. -/
theorem RightComodule.tensor_gradeLine_coact (g h : G) (v : k ⊗[k] k) :
    ((gradeLine k g).tensor (gradeLine k h)).coact v = v ⊗ₜ MonoidAlgebra.single (g * h) 1 := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    simp [RightComodule.tensor, gradeLine_coact, MonoidAlgebra.single_mul_single]
  | add v w hv hw => rw [map_add, hv, hw, add_tmul]

/-- The unit comodule `R` over a bialgebra `A`, coaction `c ↦ c ⊗ 1`. -/
def unitComodule (R A : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A] :
    RightComodule R A R where
  coact := (TensorProduct.mk R R A).flip 1
  coassoc := by
    ext
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  coact_counit := by
    ext
    simp [Bialgebra.counit_one]

/-- Degenerate case (the unit object): `R ⊗_A Q` has the coaction of `Q` transported along
`N ≅ R ⊗ N`, i.e. `1 ⊗ n ↦ Σ (1 ⊗ n₀) ⊗ n₁`: the unit comodule's coefficient `1` changes nothing.
Catalogue: qt-con-tensor-product-of-a-comodules. -/
theorem RightComodule.unitComodule_tensor_coact {R A N : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] [AddCommMonoid N] [Module R N] (Q : RightComodule R A N) (n : N) :
    ((unitComodule R A).tensor Q).coact ((1 : R) ⊗ₜ n) =
      (TensorProduct.lid R N).symm.toLinearMap.rTensor A (Q.coact n) := by
  have key : ∀ t : N ⊗[R] A,
      (LinearMap.mul' R A).lTensor (R ⊗[R] N)
          (tensorTensorTensorComm R R A N A (((1 : R) ⊗ₜ (1 : A)) ⊗ₜ t)) =
        (TensorProduct.lid R N).symm.toLinearMap.rTensor A t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a => simp
    | add t₁ t₂ h₁ h₂ => rw [tmul_add, map_add, map_add, h₁, h₂, map_add]
  simpa [RightComodule.tensor, unitComodule] using key (Q.coact n)

/-- On a NON-commutative bialgebra, `ℚ[S₃]`, `g = (0 1)`, `h = (1 2)`: the tensor square
of the regular comodule sends `g ⊗ h` to `g ⊗ h ⊗ gh`, not `g ⊗ h ⊗ hg` (`gh ≠ hg`). The
opposite multiplication convention (coefficients in the order `E₂`, `E₁`) fails here, while it
agrees with the right one over every commutative bialgebra.
Catalogue: qt-con-tensor-product-of-a-comodules. -/
theorem RightComodule.tensor_self_coact_perm :
    ((RightComodule.self ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).tensor
        (RightComodule.self ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))).coact
        (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 ⊗ₜ
          MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1) =
      (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 ⊗ₜ
          MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1) ⊗ₜ
        MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) (1 : ℚ) :=
  RightComodule.tensor_self_coact_single _ _

end Tensor

section Fusion

variable {k G : Type*} [Field k] [Monoid G]

/-- Test (fusion rules of `Vec_G`): `Ñ^{gh}_{g,h} = 1`, i.e. `k_{gh}` occurs once in
`k_g ⊗_A k_h`.
Catalogue: qt-def-fusion-coefficients-for-a-comodule-tensor-products. -/
theorem RightComodule.fusionCoeff_gradeLine_mul (g h : G) :
    (gradeLine k (g * h)).fusionCoeff (gradeLine k g) (gradeLine k h) = 1 := by
  have h1 : RightComodule.homSubmodule (gradeLine k (g * h))
      ((gradeLine k g).tensor (gradeLine k h)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro f
    show _ = _
    ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, RightComodule.tensor_gradeLine_coact,
      gradeLine_coact, LinearMap.rTensor_tmul]
  have h2 : RightComodule.homSubmodule (gradeLine k (g * h)) (gradeLine k (g * h)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro f
    show _ = _
    ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, gradeLine_coact, gradeLine_coact,
      LinearMap.rTensor_tmul]
  have e1 := congrArg (fun S : Submodule k (k →ₗ[k] k ⊗[k] k) => Module.finrank k S) h1
  have e2 := congrArg (fun S : Submodule k (k →ₗ[k] k) => Module.finrank k S) h2
  simp only [finrank_top, Module.finrank_linearMap, Module.finrank_tensorProduct,
    Module.finrank_self, mul_one] at e1 e2
  simp only [RightComodule.fusionCoeff, RightComodule.multiplicity, e1, e2, Nat.div_one]

/-- Test (fusion rules of `Vec_G`): `Ñ^{x}_{g,h} = 0` for `x ≠ gh`; there is no nonzero
comodule map `k_x → k_g ⊗_A k_h`.
Catalogue: qt-def-fusion-coefficients-for-a-comodule-tensor-products. -/
theorem RightComodule.fusionCoeff_gradeLine_of_ne {x g h : G} (hx : x ≠ g * h) :
    (gradeLine k x).fusionCoeff (gradeLine k g) (gradeLine k h) = 0 := by
  have h1 : RightComodule.homSubmodule (gradeLine k x)
      ((gradeLine k g).tensor (gradeLine k h)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hf' : ((gradeLine k g).tensor (gradeLine k h)).coact ∘ₗ f =
        f.rTensor (MonoidAlgebra k G) ∘ₗ (gradeLine k x).coact := hf
    have e := LinearMap.congr_fun hf' 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, RightComodule.tensor_gradeLine_coact,
      gradeLine_coact, LinearMap.rTensor_tmul] at e
    have e' := congrArg ((TensorProduct.rid k (k ⊗[k] k)).toLinearMap ∘ₗ
      ((Finsupp.lapply x ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap).lTensor
        (k ⊗[k] k))) e
    have h0 : f 1 = 0 := by
      simpa [hx] using e'.symm
    ext
    simpa using h0
  have e1 := congrArg (fun S : Submodule k (k →ₗ[k] k ⊗[k] k) => Module.finrank k S) h1
  simp only [finrank_bot] at e1
  simp only [RightComodule.fusionCoeff, RightComodule.multiplicity, e1, Nat.zero_div]

variable (k) in
/-- The two-dimensional `k[G]`-comodule `k_g ⊕ k_g` on `Fin 2 → k`, coaction
`v ↦ v ⊗ g`; every linear endomorphism is a comodule map, so `End(k_g ⊕ k_g) = M₂(k)`. -/
def gradePlane (g : G) : RightComodule k (MonoidAlgebra k G) (Fin 2 → k) where
  coact := (TensorProduct.mk k (Fin 2 → k) (MonoidAlgebra k G)).flip (MonoidAlgebra.single g 1)
  coassoc := by
    ext
    simp [(MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) g).comul_eq_tmul_self,
      -MonoidAlgebra.comul_single]
  coact_counit := by
    ext
    simp [(MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) g).counit_eq_one,
      -MonoidAlgebra.counit_single]

/-- Normalisation by `dim End(S)`: `k_g ⊕ k_g` occurs once in itself, although
`dim Hom(k_g ⊕ k_g, k_g ⊕ k_g) = 4` (the multiplicity is `4 / 4`, not `4`).
Catalogue: qt-def-fusion-coefficients-for-a-comodule-tensor-products. -/
theorem RightComodule.multiplicity_gradePlane_self (g : G) :
    (gradePlane k g).multiplicity (gradePlane k g) = 1 := by
  have h : RightComodule.homSubmodule (gradePlane k g) (gradePlane k g) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro f
    show _ = _
    ext
    simp [gradePlane]
  have e := congrArg (fun S : Submodule k ((Fin 2 → k) →ₗ[k] Fin 2 → k) => Module.finrank k S) h
  simp only [finrank_top, Module.finrank_linearMap, Module.finrank_fin_fun] at e
  simp only [RightComodule.multiplicity, e]

/-- Degenerate case: for the zero comodule `E = 0` (any comodule on a zero space) there are no
nonzero maps out of `E`, so its multiplicity in every comodule, and every `Ñ^E_{μν}`, is `0`.
Catalogue: qt-def-fusion-coefficients-for-a-comodule-tensor-products. -/
theorem RightComodule.fusionCoeff_of_subsingleton {A U M N : Type*} [Semiring A] [Bialgebra k A]
    [AddCommGroup U] [Module k U] [Subsingleton U] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (E : RightComodule k A U) (P : RightComodule k A M) (Q : RightComodule k A N) :
    E.fusionCoeff P Q = 0 := by
  have : Subsingleton (RightComodule.homSubmodule E (P.tensor Q)) :=
    ⟨fun f g => Subtype.ext (LinearMap.ext fun u => by rw [Subsingleton.elim u 0, map_zero,
      map_zero])⟩
  simp only [RightComodule.fusionCoeff, RightComodule.multiplicity,
    Module.finrank_zero_of_subsingleton, Nat.zero_div]

end Fusion

section Coend

variable {R C : Type*} [CommRing R] [Category C] (F : C ⥤ ModuleCat R)

open Classical in
/-- Characterisation (the defining relation): in `Coend(F)`, `F(f)* y* ⊗ x = y* ⊗ F(f) x`.
Catalogue: qt-con-coend-of-a-functor. -/
theorem CategoryTheory.Functor.fiberCoend_mk_map {X Y : C} (f : X ⟶ Y) (x : F.obj X)
    (y : Module.Dual R (F.obj Y)) :
    (Submodule.Quotient.mk
        (lof R C (fun Z => Module.Dual R (F.obj Z) ⊗[R] F.obj Z) X
          ((y ∘ₗ (F.map f).hom) ⊗ₜ x)) : F.fiberCoend) =
      Submodule.Quotient.mk
        (lof R C (fun Z => Module.Dual R (F.obj Z) ⊗[R] F.obj Z) Y
          (y ⊗ₜ (F.map f).hom x)) := by
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨X, Y, f, x, y, rfl⟩

open Classical in
/-- Non-degeneracy: the class of `y* ⊗ x` in `Coend(F)` is nonzero whenever `y*(x) ≠ 0` (the
pairing `y* ⊗ x ↦ y*(x)`, EGNO's counit, vanishes on `E`).
Catalogue: qt-con-coend-of-a-functor. -/
theorem CategoryTheory.Functor.fiberCoend_mk_ne_zero {X : C} (x : F.obj X)
    (y : Module.Dual R (F.obj X)) (hxy : y x ≠ 0) :
    (Submodule.Quotient.mk
        (lof R C (fun Z => Module.Dual R (F.obj Z) ⊗[R] F.obj Z) X
          (y ⊗ₜ x)) : F.fiberCoend) ≠ 0 := by
  let φ : (⨁ Z : C, Module.Dual R (F.obj Z) ⊗[R] F.obj Z) →ₗ[R] R :=
    toModule R C R fun Z => TensorProduct.lift (LinearMap.id : Module.Dual R (F.obj Z) →ₗ[R] _)
  have hle : F.fiberCoendRel ≤ LinearMap.ker φ := by
    rw [Functor.fiberCoendRel, Submodule.span_le]
    rintro _ ⟨X', Y', f, x', y', rfl⟩
    simp [φ, toModule_lof]
  intro h0
  have := congrArg (F.fiberCoendRel.liftQ φ hle) h0
  simp [φ, toModule_lof] at this
  exact hxy this

/-- Degenerate case: over the empty category, `⨁_X F(X)* ⊗ F(X) = 0`, so `Coend(F) = 0`.
Catalogue: qt-con-coend-of-a-functor. -/
theorem CategoryTheory.Functor.fiberCoend_subsingleton_of_isEmpty [IsEmpty C] :
    Subsingleton F.fiberCoend := by
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | _ a => ?_
  induction b using Submodule.Quotient.induction_on with | _ b => ?_
  congr 1
  exact DFinsupp.ext fun i => isEmptyElim i

/-- Test (EGNO §1.10): the coalgebra counit of `Coend(F)` is the evaluation pairing,
`ε[y* ⊗ x] = y*(x)`.
Catalogue: qt-con-coend-of-a-functor. -/
theorem CategoryTheory.Functor.fiberCoend_counit_mk [∀ X, Module.Free R (F.obj X)]
    [∀ X, Module.Finite R (F.obj X)] (X : C) (y : Module.Dual R (F.obj X)) (x : F.obj X) :
    Coalgebra.counit (R := R) (F.fiberCoendMk X (y ⊗ₜ x)) = y x := by
  classical
  change F.fiberCoendCounit _ = _
  rw [Functor.fiberCoendCounit, Functor.fiberCoendMk, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.liftQ_apply, toModule_lof, contractLeft_apply]

/-- Test (EGNO §1.10): for ANY basis `(e_i)` of `F(X)` with dual basis `(e_i*)`, the coalgebra
comultiplication of `Coend(F)` is `Δ[y* ⊗ x] = Σ_i [y* ⊗ e_i] ⊗ [e_i* ⊗ x]` (the formula does not
depend on the basis).
Catalogue: qt-con-coend-of-a-functor. -/
theorem CategoryTheory.Functor.fiberCoend_comul_mk [∀ X, Module.Free R (F.obj X)]
    [∀ X, Module.Finite R (F.obj X)] {X : C} {ι : Type*} [Fintype ι]
    (e : Module.Basis ι R (F.obj X)) (y : Module.Dual R (F.obj X)) (x : F.obj X) :
    Coalgebra.comul (R := R) (F.fiberCoendMk X (y ⊗ₜ x)) =
      ∑ i, F.fiberCoendMk X (y ⊗ₜ e i) ⊗ₜ F.fiberCoendMk X (e.coord i ⊗ₜ x) := by
  classical
  have hmk : F.fiberCoendComul (F.fiberCoendMk X (y ⊗ₜ x)) =
      ∑ i, F.fiberCoendMk X (y ⊗ₜ Module.Free.chooseBasis R (F.obj X) i) ⊗ₜ
        F.fiberCoendMk X ((Module.Free.chooseBasis R (F.obj X)).coord i ⊗ₜ x) := by
    have h : F.fiberCoendComul (F.fiberCoendMk X (y ⊗ₜ x)) = F.fiberCoendComulAux X (y ⊗ₜ x) :=
      (Submodule.liftQ_apply _ _ _).trans (toModule_lof R _ _)
    rw [h]
    simp only [Functor.fiberCoendComulAux, LinearMap.sum_apply, TensorProduct.map_tmul,
      LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  change F.fiberCoendComul _ = _
  rw [hmk]
  set b := Module.Free.chooseBasis R (F.obj X)
  symm
  calc _ = ∑ i, ∑ j, b.coord j (e i) •
        (F.fiberCoendMk X (y ⊗ₜ b j) ⊗ₜ[R] F.fiberCoendMk X (e.coord i ⊗ₜ x)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← b.sum_repr (e i), tmul_sum, _root_.map_sum, sum_tmul]
        simp only [tmul_smul, _root_.map_smul, ← smul_tmul', Module.Basis.coord_apply]
    _ = ∑ j, ∑ i, b.coord j (e i) •
        (F.fiberCoendMk X (y ⊗ₜ b j) ⊗ₜ[R] F.fiberCoendMk X (e.coord i ⊗ₜ x)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← e.sum_dual_apply_smul_coord (b.coord j), sum_tmul, _root_.map_sum,
          tmul_sum]
        simp only [tmul_smul, ← smul_tmul', _root_.map_smul]

/-- Test (gluing ACROSS objects): for the constant functor `Fin 2 ⥤ ModuleCat ℚ` at `ℚ` and the
arrow `f : 0 ⟶ 1`, the class of `(id ∘ F(f)) ⊗ 1` in the `0`-summand equals the class of
`id ⊗ F(f) 1` in the `1`-summand. A relation `E` spanned only by endomorphisms `X ⟶ X` leaves
the two summands apart (the `0`-summand evaluation pairing separates them).
Catalogue: qt-con-coend-of-a-functor. -/
theorem CategoryTheory.Functor.fiberCoendMk_const_fin_two :
    ((Functor.const (Fin 2)).obj (ModuleCat.of ℚ ℚ)).fiberCoendMk 0
        ((LinearMap.id ∘ₗ (((Functor.const (Fin 2)).obj (ModuleCat.of ℚ ℚ)).map
          (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))).hom) ⊗ₜ (1 : ℚ)) =
      ((Functor.const (Fin 2)).obj (ModuleCat.of ℚ ℚ)).fiberCoendMk 1
        (LinearMap.id ⊗ₜ (((Functor.const (Fin 2)).obj (ModuleCat.of ℚ ℚ)).map
          (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))).hom (1 : ℚ)) := by
  rw [Functor.fiberCoendMk, Functor.fiberCoendMk, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨0, 1, homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _),
    (1 : ℚ), LinearMap.id, rfl⟩

end Coend

section Commutator

/-- Characterisation: `κ` is closed.
Catalogue: qt-def-the-subspace-of-commutator-closure. -/
theorem Submodule.isClosed_commutatorClosure (𝕜 N H : Type*) [Ring 𝕜] [AddCommGroup H]
    [Module 𝕜 H] [TopologicalSpace H] [ContinuousAdd H] [ContinuousConstSMul 𝕜 H] [SMul N H]
    [SMul Nᵐᵒᵖ H] : IsClosed (Submodule.commutatorClosure 𝕜 N H : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Degenerate case: for `ℚ` acting on itself on both sides (a commutative algebra acting
centrally) there are no nonzero commutators, so `κ = 0`.
Catalogue: qt-def-the-subspace-of-commutator-closure. -/
theorem Submodule.commutatorClosure_rat : Submodule.commutatorClosure ℚ ℚ ℚ = ⊥ := by
  rw [eq_bot_iff]
  refine Submodule.topologicalClosure_minimal _ ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨x, ξ, rfl⟩
    simp [mul_comm]
  · rw [Submodule.bot_coe]
    exact isClosed_singleton

/-- Non-instance: for `M₂(ℚ)` viewed as a bimodule over itself, `κ` lies in
the trace-zero matrices, so the (central) identity is not in `κ`.
Catalogue: qt-def-the-subspace-of-commutator-closure. -/
theorem Submodule.one_notMem_commutatorClosure_matrix :
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∉
      Submodule.commutatorClosure ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have hset : ((LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ)) :
      Set (Matrix (Fin 2) (Fin 2) ℚ)) = {A | A.trace = 0} := by
    ext A
    simp
  have hle : Submodule.commutatorClosure ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (Matrix (Fin 2) (Fin 2) ℚ) ≤ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨x, ξ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact Matrix.trace_mul_comm x ξ
    · rw [hset]
      exact isClosed_eq (continuous_id.matrix_trace) continuous_const
  have := hle h
  simp [Matrix.trace_one] at this

end Commutator

section Trace

/-- Degenerate case: for a commutative bialgebra every functional is trace-like, `G = A*`.
Catalogue: qt-def-the-subalgebra-of-trace-like-cyclic-functionals-on-a-hopf-al,
qt-def-the-trace-type-subalgebra-g-a-of-a-hopf-algebra. -/
theorem Bialgebra.traceFunctionals_eq_top (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Bialgebra R A] : Bialgebra.traceFunctionals R A = ⊤ := by
  rw [Algebra.eq_top_iff]
  intro l
  show ∀ a b : A, l (a * b) = l (b * a)
  intro a b
  rw [mul_comm]

/-- Non-instance: on the group algebra `ℚ[S₃]`, the coefficient of `(0 1)(1 2)` is not
trace-like (it is not a class function), so `G ≠ A*` for noncommutative `A`.
Catalogue: qt-def-the-trace-type-subalgebra-g-a-of-a-hopf-algebra. -/
theorem Bialgebra.exists_notMem_traceFunctionals_perm :
    ∃ l : Module.Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))),
      toConv l ∉ Bialgebra.traceFunctionals ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  classical
  refine ⟨Finsupp.lapply (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap, ?_⟩
  intro h
  have h' : ∀ a b : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)),
      (Finsupp.lapply (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap) (a * b) =
      (Finsupp.lapply (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap) (b * a) := h
  have := h' (MonoidAlgebra.single (Equiv.swap 0 1) 1) (MonoidAlgebra.single (Equiv.swap 1 2) 1)
  simp [MonoidAlgebra.single_mul_single, hne.symm] at this

end Trace

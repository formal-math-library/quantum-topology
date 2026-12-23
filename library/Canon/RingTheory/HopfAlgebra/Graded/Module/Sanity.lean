import Canon.RingTheory.HopfAlgebra.Graded.Module
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.GradedAlgebra.Basic

noncomputable section

open TensorProduct Coalgebra DirectSum

namespace GradedModuleSanity

section Module

variable {R A N : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup N] [Module R N]
  [Module A N] [IsScalarTower R A N]

/-- The action map `ξ` of `A` on itself is the product `φ` (the regular representation).
Catalogue: ht-def-module-over-an-algebra-2. -/
theorem lift_lsmul_self :
    TensorProduct.lift (Algebra.lsmul R R A : A →ₐ[R] Module.End R A).toLinearMap =
      LinearMap.mul' R A := by
  ext a b
  simp [LinearMap.mul'_apply]

omit [Module A N] [IsScalarTower R A N] in
/-- The extended module `A ⊗ N` (Mathlib's instance) has action map `φ ⊗ id`.
Catalogue: ht-def-module-over-an-algebra-2. -/
theorem lift_lsmul_extended :
    TensorProduct.lift
        (Algebra.lsmul R R (A ⊗[R] N) : A →ₐ[R] Module.End R (A ⊗[R] N)).toLinearMap =
      (LinearMap.mul' R A).rTensor N ∘ₗ (TensorProduct.assoc R A A N).symm.toLinearMap := by
  refine TensorProduct.ext' fun a x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [tmul_add]
  | tmul b n => simp [TensorProduct.smul_tmul', LinearMap.mul'_apply]

/-- The map `A ⊗ N → N`, `a ⊗ n ↦ a n`, kills the relations, so it descends to `A ⊗_A N → N`.
Catalogue: ht-def-tensor-product-over-an-algebra. -/
theorem relations_self_le_ker : RelativeTensorProduct.relations R A A N ≤
    LinearMap.ker
      (TensorProduct.lift (Algebra.lsmul R R N : A →ₐ[R] Module.End R N).toLinearMap) := by
  intro z hz
  simp only [RelativeTensorProduct.relations, LinearMap.mem_range] at hz
  obtain ⟨x, rfl⟩ := hz
  rw [LinearMap.mem_ker]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul x n =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_tmul, map_add, map_add, hx, hy, add_zero]
    | tmul a b => simp

end Module

section Relative

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

/-- The balancing relation: `(m a) ⊗ n = m ⊗ (a n)` in `M ⊗_A N`.
Catalogue: ht-def-tensor-product-over-an-algebra. -/
theorem relativeTensorProduct_mk_smul_tmul (m : M) (a : A) (n : N) :
    (Submodule.Quotient.mk ((MulOpposite.op a • m) ⊗ₜ[R] n) : RelativeTensorProduct R A M N) =
      Submodule.Quotient.mk (m ⊗ₜ[R] (a • n)) := by
  rw [Submodule.Quotient.eq]
  simp only [RelativeTensorProduct.relations, LinearMap.mem_range]
  exact ⟨(m ⊗ₜ a) ⊗ₜ n, by simp⟩

end Relative

section Indecomposables

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (ε : A →ₐ[R] R)

/-- `Q_A A = A / IA`: the class of `a` in `Q_A A` vanishes iff `ε a = 0`.
Catalogue: ht-def-module-of-indecomposables-of-a-module-over-an-algebra. -/
theorem indecomposables_self_mk_eq_zero_iff (a : A) :
    (Submodule.Quotient.mk a : Module.Indecomposables ε A) = 0 ↔ ε a = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Module.decomposables]
  constructor
  · intro h
    refine Submodule.smul_induction_on (p := fun x : A => ε x = 0) h (fun r hr n _ => ?_)
      (fun x y hx hy => ?_)
    · simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hr
      rw [smul_eq_mul, map_mul, hr, zero_mul]
    · rw [map_add, hx, hy, add_zero]
  · intro h
    have : a • (1 : A) ∈ LinearMap.ker ε.toLinearMap • (⊤ : Submodule R A) :=
      Submodule.smul_mem_smul (by simpa using h) Submodule.mem_top
    simpa using this

/-- `Q_A(IA) = QA = IA/IA²`: an element of `IA` vanishes in `Q_A(IA)` iff it lies in
`IA · IA`.
Catalogue: ht-def-module-of-indecomposables-of-a-module-over-an-algebra. -/
theorem indecomposables_augmentationIdeal_mk_eq_zero_iff (x : RingHom.ker ε) :
    (Submodule.Quotient.mk x : Module.Indecomposables ε (RingHom.ker ε)) = 0 ↔
      (x : A) ∈ LinearMap.ker ε.toLinearMap * LinearMap.ker ε.toLinearMap := by
  rw [Submodule.Quotient.mk_eq_zero, Module.decomposables]
  constructor
  · intro h
    refine Submodule.smul_induction_on
      (p := fun y : RingHom.ker ε => (y : A) ∈ LinearMap.ker ε.toLinearMap *
        LinearMap.ker ε.toLinearMap) h (fun r hr n _ => ?_) (fun y z hy hz => ?_)
    · have hn : (n : A) ∈ LinearMap.ker ε.toLinearMap := by
        have h₀ := n.2
        rw [RingHom.mem_ker] at h₀
        simpa using h₀
      simpa using Submodule.mul_mem_mul hr hn
    · simpa using add_mem hy hz
  · intro h
    have key : ∃ hy : (x : A) ∈ RingHom.ker ε, (⟨x, hy⟩ : RingHom.ker ε) ∈
        LinearMap.ker ε.toLinearMap • (⊤ : Submodule R (RingHom.ker ε)) := by
      refine Submodule.mul_induction_on
        (C := fun y => ∃ hy : y ∈ RingHom.ker ε, (⟨y, hy⟩ : RingHom.ker ε) ∈
          LinearMap.ker ε.toLinearMap • (⊤ : Submodule R (RingHom.ker ε))) h
        (fun a ha b hb => ?_) (fun y z ⟨hy, py⟩ ⟨hz, pz⟩ => ⟨add_mem hy hz, ?_⟩)
      · have hb' : b ∈ RingHom.ker ε := by simpa [RingHom.mem_ker] using hb
        refine ⟨(RingHom.ker ε).mul_mem_left a hb', ?_⟩
        exact Submodule.smul_mem_smul (N := ⊤) (n := (⟨b, hb'⟩ : RingHom.ker ε)) ha
          Submodule.mem_top
      · exact add_mem py pz
    obtain ⟨_, hx⟩ := key
    exact hx

end Indecomposables

section Comodule

variable {R C N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid N] [Module R N]

/-- The coaction `ν : N → C ⊗ N` is a map of comodules into the coextended comodule.
Catalogue: ht-def-comodule-over-a-coalgebra. -/
theorem coact_mem_hom_coextended (Q : LeftComodule R C N) :
    Q.coact ∈ Q.hom (LeftComodule.coextended R C N) := by
  rw [LeftComodule.hom, LinearMap.mem_eqLocus]
  ext n
  simpa [LeftComodule.coextended] using LinearMap.congr_fun Q.coassoc n

/-- Under `C ⊗ R ≅ C`, the coextended comodule on `R` is the regular comodule `(C, ψ)`.
Catalogue: ht-def-comodule-over-a-coalgebra. -/
theorem coextended_rid :
    (TensorProduct.rid R C).toLinearMap.lTensor C ∘ₗ (LeftComodule.coextended R C R).coact =
      (LeftComodule.self R C).coact ∘ₗ (TensorProduct.rid R C).toLinearMap := by
  refine TensorProduct.ext' fun c r => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LeftComodule.coextended,
    LeftComodule.self, LinearMap.rTensor_tmul, TensorProduct.rid_tmul, map_smul]
  induction comul (R := R) c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [add_tmul, smul_add]
  | tmul p q => simp [TensorProduct.tmul_smul]

/-- The regular comodule of a bialgebra has primitives `P_C(C) = R · 1`: `Δ x = 1 ⊗ x` iff `x` is a
multiple of `1`. (This is why the source passes to `JC`.)
Catalogue: ht-def-module-of-primitives-of-a-comodule-over-a-coalgebra. -/
theorem mem_primitives_self_iff {B : Type*} [Semiring B] [Bialgebra R B] (x : B) :
    x ∈ (LeftComodule.self R B).primitives 1 ↔ ∃ r : R, r • (1 : B) = x := by
  simp only [LeftComodule.primitives, LeftComodule.self, LinearMap.mem_eqLocus,
    TensorProduct.mk_apply, GroupLike.val_one]
  constructor
  · intro h
    refine ⟨counit (R := R) x, ?_⟩
    have := congrArg (fun y => TensorProduct.rid R B ((counit (R := R) (A := B)).lTensor B y)) h
    simpa [Coalgebra.lTensor_counit_comul] using this.symm
  · rintro ⟨r, rfl⟩
    simp [TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]

end Comodule

section Primitives

/-- `P_C(JC) = PC = ker ψ̄`: let `C` be a connected `ℕ`-graded bialgebra and `JC = C ⧸ R·1`
with a coaction for which the quotient map `C → JC` is a comodule map. Then the class of `x` is
`C`-primitive in `JC` iff `(mkQ ⊗ mkQ)(Δ x) = 0`. The grading `_hψ` and connectedness `_hconn`
are the source's setting; the proof needs only `ε 1 = 1`, so they go unused.
Catalogue: ht-def-module-of-primitives-of-a-comodule-over-a-coalgebra. -/
theorem mkQ_mem_primitives_iff {R C : Type*} [CommRing R] [Ring C] [Bialgebra R C]
    (𝒞 : ℕ → Submodule R C) [GradedAlgebra 𝒞] (_hconn : 𝒞 0 = Submodule.span R {(1 : C)})
    (_hψ : ∀ i (c : C), c ∈ 𝒞 i → comul (R := R) c ∈ ⨆ p : ℕ × ℕ, ⨆ (_ : p.1 + p.2 = i),
      LinearMap.range (TensorProduct.map (𝒞 p.1).subtype (𝒞 p.2).subtype))
    (J : LeftComodule R C (C ⧸ Submodule.span R {(1 : C)}))
    (hJ : J.coact ∘ₗ (Submodule.span R {(1 : C)}).mkQ =
      (Submodule.span R {(1 : C)}).mkQ.lTensor C ∘ₗ comul) (x : C) :
    (Submodule.span R {(1 : C)}).mkQ x ∈ J.primitives 1 ↔
      TensorProduct.map (Submodule.span R {(1 : C)}).mkQ (Submodule.span R {(1 : C)}).mkQ
        (comul (R := R) x) = 0 := by
  have h1 : (Submodule.span R {(1 : C)}).mkQ (1 : C) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self 1)
  obtain ⟨z, hz⟩ : ∃ z, (Submodule.span R {(1 : C)}).mkQ.lTensor C (comul (R := R) x) = z :=
    ⟨_, rfl⟩
  have hJx : J.coact ((Submodule.span R {(1 : C)}).mkQ x) = z := by
    rw [← hz, ← LinearMap.comp_apply, hJ, LinearMap.comp_apply]
  have hmap : TensorProduct.map (Submodule.span R {(1 : C)}).mkQ
      (Submodule.span R {(1 : C)}).mkQ (comul (R := R) x) =
      (Submodule.span R {(1 : C)}).mkQ.rTensor _ z := by
    rw [← hz, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  simp only [LeftComodule.primitives, LinearMap.mem_eqLocus, TensorProduct.mk_apply,
    GroupLike.val_one, hJx, hmap]
  constructor
  · intro h
    rw [h, LinearMap.rTensor_tmul, h1, zero_tmul]
  · intro h
    let e : C →ₗ[R] C := Algebra.linearMap R C ∘ₗ counit
    have hle : Submodule.span R {(1 : C)} ≤ LinearMap.ker (LinearMap.id - e) := by
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      simp [e]
    have hπ : (Submodule.span R {(1 : C)}).liftQ (LinearMap.id - e) hle ∘ₗ
        (Submodule.span R {(1 : C)}).mkQ = LinearMap.id - e :=
      Submodule.liftQ_mkQ _ _ _
    have h2 : (LinearMap.id - e).rTensor _ z = 0 := by
      rw [← hπ, LinearMap.rTensor_comp, LinearMap.comp_apply, h, map_zero]
    have h3 : (counit (R := R) (A := C)).rTensor _ z =
        (1 : R) ⊗ₜ (Submodule.span R {(1 : C)}).mkQ x := by
      rw [← hz, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
        LinearMap.lTensor_tmul]
    have h4 : e.rTensor _ z = (1 : C) ⊗ₜ (Submodule.span R {(1 : C)}).mkQ x := by
      rw [LinearMap.rTensor_comp, LinearMap.comp_apply, h3, LinearMap.rTensor_tmul,
        Algebra.linearMap_apply, map_one]
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, LinearMap.rTensor_id, LinearMap.id_apply, h4,
      sub_eq_zero] at h2
    exact h2

/-- The primitives of the coextended comodule `C ⊗ N` of a bialgebra are `P_C(C ⊗ N) = 1 ⊗ N`.
Catalogue: ht-def-module-of-primitives-of-a-comodule-over-a-coalgebra. -/
theorem mem_primitives_coextended_iff {R B N : Type*} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup N] [Module R N] (x : B ⊗[R] N) :
    x ∈ (LeftComodule.coextended R B N).primitives 1 ↔ ∃ n : N, x = (1 : B) ⊗ₜ n := by
  let f : B ⊗[R] (B ⊗[R] N) →ₗ[R] B ⊗[R] N :=
    ((TensorProduct.lid R N).toLinearMap ∘ₗ (counit (R := R) (A := B)).rTensor N).lTensor B
  have hw (w : B ⊗[R] B) (n : N) : f (TensorProduct.assoc R B B N (w ⊗ₜ n)) =
      TensorProduct.rid R B ((counit (R := R) (A := B)).lTensor B w) ⊗ₜ n := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
    | tmul p q =>
      simp only [f, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        TensorProduct.rid_tmul, TensorProduct.smul_tmul]
  have hf (y : B ⊗[R] N) : f ((LeftComodule.coextended R B N).coact y) = y := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
    | tmul c n =>
      simp only [LeftComodule.coextended, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, hw, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  simp only [LeftComodule.primitives, LinearMap.mem_eqLocus, TensorProduct.mk_apply,
    GroupLike.val_one]
  constructor
  · intro h
    refine ⟨TensorProduct.lid R N ((counit (R := R) (A := B)).rTensor N x), ?_⟩
    have := hf x
    rw [h] at this
    simpa only [f, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe] using
      this.symm
  · rintro ⟨n, rfl⟩
    simp only [LeftComodule.coextended, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.assoc_tmul]

end Primitives

section Graded

variable {R : Type*} [CommRing R] {M N P Q : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (𝒩 : ℤ → Submodule R N) (ℬ : ℤ → Submodule R P) [Decomposition 𝒩] [Decomposition ℬ]

/-- The Koszul sign: `γ(n ⊗ p) = (-1)^{ij} p ⊗ n` for `n ∈ N_i`, `p ∈ P_j`.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem koszulComm_tmul_of_mem {i j : ℤ} {n : N} {p : P} (hn : n ∈ 𝒩 i) (hp : p ∈ ℬ j) :
    TensorProduct.koszulComm 𝒩 ℬ (n ⊗ₜ p) = ((-1 : ℤˣ) ^ (j * i)) • (p ⊗ₜ n) := by
  rw [TensorProduct.koszulComm]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, decomposeLinearEquiv_apply,
    decompose_of_mem 𝒩 hn, decompose_of_mem ℬ hp]
  rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, TensorProduct.gradedComm_of_tmul_of,
    map_zsmul_unit, TensorProduct.congr_symm_tmul]
  simp [decomposeLinearEquiv_symm_apply, DirectSum.lof_eq_of, decompose_symm_of]

/-- The signed middle switch on homogeneous middle factors:
`(m ⊗ n) ⊗ (p ⊗ q) ↦ (-1)^{ij} (m ⊗ p) ⊗ (n ⊗ q)` for `n ∈ N_i`, `p ∈ P_j`.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem koszulTensorTensorTensorComm_tmul {i j : ℤ} (m : M) {n : N} {p : P} (q : Q)
    (hn : n ∈ 𝒩 i) (hp : p ∈ ℬ j) :
    TensorProduct.koszulTensorTensorTensorComm (M := M) (Q := Q) 𝒩 ℬ ((m ⊗ₜ n) ⊗ₜ (p ⊗ₜ q)) =
      ((-1 : ℤˣ) ^ (j * i)) • ((m ⊗ₜ p) ⊗ₜ (n ⊗ₜ q)) := by
  simp only [TensorProduct.koszulTensorTensorTensorComm, LinearEquiv.trans_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul, TensorProduct.assoc_tmul,
    LinearEquiv.refl_apply, koszulComm_tmul_of_mem 𝒩 ℬ hn hp]
  simp [Units.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The Koszul switch is unsigned when its second factor has degree `0`. -/
theorem koszulComm_tmul_of_mem_zero (n : N) {p : P} (hp : p ∈ ℬ 0) :
    TensorProduct.koszulComm 𝒩 ℬ (n ⊗ₜ p) = p ⊗ₜ n := by
  induction n using DirectSum.Decomposition.inductionOn 𝒩 with
  | zero => simp only [zero_tmul, map_zero, tmul_zero]
  | homogeneous m => rw [koszulComm_tmul_of_mem 𝒩 ℬ m.2 hp, zero_mul, zpow_zero, one_smul]
  | add m m' hm hm' => rw [add_tmul, map_add, hm, hm', tmul_add]

/-- The middle switch is unsigned when its third factor has degree `0`. -/
theorem koszulTensorTensorTensorComm_tmul_of_mem_zero (m : M) (n : N) {p : P} (q : Q)
    (hp : p ∈ ℬ 0) :
    TensorProduct.koszulTensorTensorTensorComm (M := M) (Q := Q) 𝒩 ℬ ((m ⊗ₜ n) ⊗ₜ (p ⊗ₜ q)) =
      (m ⊗ₜ p) ⊗ₜ (n ⊗ₜ q) := by
  simp only [TensorProduct.koszulTensorTensorTensorComm, LinearEquiv.trans_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul, TensorProduct.assoc_tmul,
    LinearEquiv.refl_apply, koszulComm_tmul_of_mem_zero 𝒩 ℬ n hp]

variable {A : Type*} [Ring A] [Algebra R A] [Coalgebra R A] (𝒜 : ℤ → Submodule R A)
  [Decomposition 𝒜]

/-- The diagonal action on homogeneous elements: if `ψ a = a' ⊗ a''` with `a'' ∈ A_j` and
`n ∈ N_i`, then `a (n ⊗ p) = (-1)^{ij} (a' n) ⊗ (a'' p)`.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem diagonalAction_tmul [Module A N] [IsScalarTower R A N] [Module A P] [IsScalarTower R A P]
    {i j : ℤ} {a a' a'' : A} {n : N} (p : P) (ha : comul (R := R) a = a' ⊗ₜ a'')
    (ha'' : a'' ∈ 𝒜 j) (hn : n ∈ 𝒩 i) :
    Module.diagonalAction 𝒩 𝒜 (a ⊗ₜ (n ⊗ₜ p)) =
      ((-1 : ℤˣ) ^ (i * j)) • ((a' • n) ⊗ₜ (a'' • p)) := by
  simp only [Module.diagonalAction, LinearMap.comp_apply, LinearMap.rTensor_tmul, ha,
    LinearEquiv.coe_coe, koszulTensorTensorTensorComm_tmul 𝒜 𝒩 a' p ha'' hn]
  simp

/-- The diagonal coaction on homogeneous elements: if `ν n = a ⊗ m`, `ν' p = b ⊗ p'` with
`m ∈ N_i`, `b ∈ A_j`, then `n ⊗ p ↦ (-1)^{ij} (a b) ⊗ m ⊗ p'`.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
theorem diagonalCoact_tmul (U : LeftComodule R A N) (V : LeftComodule R A P) {i j : ℤ}
    {n m : N} {p p' : P} {a b : A} (hn : U.coact n = a ⊗ₜ m) (hp : V.coact p = b ⊗ₜ p')
    (hm : m ∈ 𝒩 i) (hb : b ∈ 𝒜 j) :
    LeftComodule.diagonalCoact 𝒩 𝒜 U V (n ⊗ₜ p) =
      ((-1 : ℤˣ) ^ (j * i)) • ((a * b) ⊗ₜ (m ⊗ₜ p')) := by
  simp only [LeftComodule.diagonalCoact, LinearMap.comp_apply, TensorProduct.map_tmul, hn, hp,
    LinearEquiv.coe_coe, koszulTensorTensorTensorComm_tmul 𝒩 𝒜 a p' hm hb]
  simp [LinearMap.mul'_apply]

end Graded

section Agreement

variable {R : Type*} [CommRing R] {N P B : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [Ring B] [Bialgebra R B] (𝒩 : ℤ → Submodule R N)
  (𝒝 : ℤ → Submodule R B) [Decomposition 𝒩] [Decomposition 𝒝]

/-- In degree `0` the diagonal coaction agrees with the unsigned diagonal comodule
`LeftComodule.tensor` of a bialgebra.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
theorem diagonalCoact_eq_tensor_of_mem_zero (U : LeftComodule R B N) (V : LeftComodule R B P)
    {j : ℤ} {n m : N} {p p' : P} {a b : B} (hn : U.coact n = a ⊗ₜ m) (hp : V.coact p = b ⊗ₜ p')
    (hm : m ∈ 𝒩 0) (hb : b ∈ 𝒝 j) :
    LeftComodule.diagonalCoact 𝒩 𝒝 U V (n ⊗ₜ p) = (U.tensor V).coact (n ⊗ₜ p) := by
  rw [diagonalCoact_tmul 𝒩 𝒝 U V hn hp hm hb]
  simp [LeftComodule.tensor, hn, hp, LinearMap.mul'_apply]

end Agreement

section Structures

variable {R : Type*} [CommRing R]

/-- In a graded module that is all of degree `0`, only zero has another degree. -/
theorem eq_zero_of_mem {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ℤ → Submodule R M)
    [Decomposition ℳ] (h : ℳ 0 = ⊤) {n : ℤ} (hn : n ≠ 0) {m : M} (hm : m ∈ ℳ n) : m = 0 := by
  rw [← decompose_of_mem_same ℳ hm]
  exact decompose_of_mem_ne ℳ (i := 0) (h ▸ Submodule.mem_top) hn.symm

/-- The middle switch is unsigned when its second factor has degree `0`. -/
theorem koszulTensorTensorTensorComm_tmul_of_zero_mem {M N P Q : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] (𝒩 : ℤ → Submodule R N) (𝒬 : ℤ → Submodule R P) [Decomposition 𝒩]
    [Decomposition 𝒬] (m : M) {n : N} (p : P) (q : Q) (hn : n ∈ 𝒩 0) :
    TensorProduct.koszulTensorTensorTensorComm (M := M) (Q := Q) 𝒩 𝒬 ((m ⊗ₜ n) ⊗ₜ (p ⊗ₜ q)) =
      (m ⊗ₜ p) ⊗ₜ (n ⊗ₜ q) := by
  induction p using DirectSum.Decomposition.inductionOn 𝒬 with
  | zero => simp only [zero_tmul, tmul_zero, map_zero]
  | homogeneous p =>
    rw [koszulTensorTensorTensorComm_tmul 𝒩 𝒬 m q hn p.2, mul_zero, zpow_zero, one_smul]
  | add p p' hp hp' => simp only [add_tmul, tmul_add, map_add, hp, hp']

/-- `R`, an `A`-module through the counit `ε` of a graded bialgebra (`a r = ε(a) r`) and graded in
degree `0`, is an `A`-module algebra.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem isModuleAlgebra_of_smul_eq_counit_mul {A : Type*} [Ring A] [Bialgebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedBialgebra 𝒜] [Module A R] [IsScalarTower R A R]
    (hε : ∀ (a : A) (r : R), a • r = counit (R := R) a * r) (𝒢 : ℤ → Submodule R R)
    [GradedAlgebra 𝒢] (h𝒢 : 𝒢 0 = ⊤) :
    Module.IsModuleAlgebra 𝒜 𝒢 where
  smul_mem {i j a r} ha hr := by
    rw [hε]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [zero_add, ← smul_eq_mul]
      exact Submodule.smul_mem _ _ hr
    · rw [GradedCoalgebra.counit_eq_zero i hi a ha, zero_mul]
      exact zero_mem _
  smul_mul a x y := by
    have hw (w : A ⊗[R] A) (x y : R) : LinearMap.mul' R R (TensorProduct.map
        (TensorProduct.lift (Algebra.lsmul R R R : A →ₐ[R] Module.End R R).toLinearMap)
        (TensorProduct.lift (Algebra.lsmul R R R : A →ₐ[R] Module.End R R).toLinearMap)
        (TensorProduct.koszulTensorTensorTensorComm 𝒜 𝒢 (w ⊗ₜ (x ⊗ₜ y)))) =
        LinearMap.mul' R R (TensorProduct.map counit counit w) * (x * y) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero, zero_mul]
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv, add_mul]
      | tmul a' a'' =>
        rw [koszulTensorTensorTensorComm_tmul_of_mem_zero 𝒜 𝒢 a' a'' y (h𝒢 ▸ Submodule.mem_top)]
        simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mul'_apply,
          AlgHom.toLinearMap_apply, Algebra.lsmul_coe, hε]
        ring
    rw [Module.diagonalAction, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, hw, hε, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
      Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one]
  smul_one a := by rw [hε, smul_eq_mul]

/-- The module-algebra law on homogeneous elements carries the Koszul sign: if `ψ a = a' ⊗ a''`
with `a'' ∈ A_j` and `x ∈ B_i`, then `a (x y) = (-1)^{ij} (a' x) (a'' y)`.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem IsModuleAlgebra.smul_mul_of_mem {A : Type*} [Ring A] [Algebra R A] [Coalgebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {B : Type*} [Ring B] [Algebra R B] [Module A B]
    [IsScalarTower R A B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
    (h : Module.IsModuleAlgebra 𝒜 ℬ) {i j : ℤ} {a a' a'' : A} {x : B} (y : B)
    (ha : comul (R := R) a = a' ⊗ₜ a'') (ha'' : a'' ∈ 𝒜 j) (hx : x ∈ ℬ i) :
    a • (x * y) = ((-1 : ℤˣ) ^ (i * j)) • ((a' • x) * (a'' • y)) := by
  rw [h.smul_mul, diagonalAction_tmul ℬ 𝒜 y ha ha'' hx, map_zsmul_unit, LinearMap.mul'_apply]

/-- **A group of automorphisms of a graded algebra** makes it a module algebra over the group ring,
which has degree `0`, exactly if the automorphisms preserve degrees.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem isModuleAlgebra_monoidAlgebra_iff {G B : Type*} [Group G] [Ring B] [Algebra R B]
    [Module (MonoidAlgebra R G) B] [IsScalarTower R (MonoidAlgebra R G) B] (ρ : G →* B ≃ₐ[R] B)
    (hρ : ∀ g x, MonoidAlgebra.of R G g • x = ρ g x) (𝒜 : ℤ → Submodule R (MonoidAlgebra R G))
    [GradedAlgebra 𝒜] (h𝒜 : 𝒜 0 = ⊤) (ℬ : ℤ → Submodule R B) [GradedAlgebra ℬ] :
    Module.IsModuleAlgebra 𝒜 ℬ ↔ ∀ g i, ∀ x ∈ ℬ i, ρ g x ∈ ℬ i := by
  have hs (g : G) (r : R) (x : B) : (MonoidAlgebra.single g r : MonoidAlgebra R G) • x =
      r • ρ g x := by
    rw [← hρ, ← smul_assoc, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  refine ⟨fun h g i x hx => ?_, fun h => ⟨fun {i j a x} ha hx => ?_, fun a x y => ?_, fun a => ?_⟩⟩
  · rw [← hρ, ← zero_add i]
    exact h.smul_mem (h𝒜 ▸ Submodule.mem_top) hx
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [zero_add]
      clear ha
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [zero_smul]; exact zero_mem _
      | add a b ha hb => rw [add_smul]; exact add_mem ha hb
      | single g r => rw [hs]; exact Submodule.smul_mem _ _ (h g j x hx)
    · rw [eq_zero_of_mem 𝒜 h𝒜 hi ha, zero_smul]
      exact zero_mem _
  · induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [zero_smul, zero_tmul, map_zero]
    | add a b ha hb => simp only [add_smul, add_tmul, map_add, ha, hb]
    | single g r =>
      rw [hs, map_mul, Module.diagonalAction, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
        TensorProduct.map_tmul, LinearEquiv.coe_coe,
        koszulTensorTensorTensorComm_tmul_of_zero_mem 𝒜 ℬ _ _ _ (h𝒜 ▸ Submodule.mem_top)]
      simp [hs]
  · induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [zero_smul, map_zero]
    | add a b ha hb => simp only [add_smul, map_add, ha, hb]
    | single g r => simp [hs]

/-- A graded bialgebra concentrated in degree `0` is a module coalgebra over itself (the regular
action): `Δ(a x) = Δa Δx` and `ε(a x) = ε(a) ε(x)`.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem isModuleCoalgebra_self {A : Type*} [Ring A] [Bialgebra R A] (𝒜 : ℤ → Submodule R A)
    [GradedBialgebra 𝒜] (h𝒜 : 𝒜 0 = ⊤) :
    Module.IsModuleCoalgebra 𝒜 𝒜 where
  smul_mem ha hx := SetLike.GradedMul.mul_mem ha hx
  comul_smul a x := by
    have hvw (v w : A ⊗[R] A) : TensorProduct.map
        (TensorProduct.lift (Algebra.lsmul R R A : A →ₐ[R] Module.End R A).toLinearMap)
        (TensorProduct.lift (Algebra.lsmul R R A : A →ₐ[R] Module.End R A).toLinearMap)
        (TensorProduct.koszulTensorTensorTensorComm 𝒜 𝒜 (v ⊗ₜ w)) = v * w := by
      induction v using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero, zero_mul]
      | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu', add_mul]
      | tmul a' a'' =>
        induction w using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, mul_zero]
        | add u u' hu hu' => simp only [tmul_add, map_add, hu, hu', mul_add]
        | tmul x' x'' =>
          rw [koszulTensorTensorTensorComm_tmul_of_mem_zero 𝒜 𝒜 a' a'' x''
            (h𝒜 ▸ Submodule.mem_top)]
          simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
            Algebra.lsmul_coe, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul]
    rw [Module.diagonalAction, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, hvw, smul_eq_mul, Bialgebra.comul_mul]
  counit_smul a x := by rw [smul_eq_mul, Bialgebra.counit_mul]

/-- The module-coalgebra law on homogeneous elements carries the Koszul sign: if
`ψ a = a' ⊗ a''` with `a'' ∈ A_j` and `Δ x = x' ⊗ x''` with `x' ∈ B_i`, then
`Δ(a x) = (-1)^{ij} (a' x') ⊗ (a'' x'')`.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem IsModuleCoalgebra.comul_smul_of_mem {A : Type*} [Ring A] [Algebra R A] [Coalgebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {B : Type*} [AddCommGroup B] [Module R B]
    [Coalgebra R B] [Module A B] [IsScalarTower R A B] {ℬ : ℤ → Submodule R B}
    [GradedCoalgebra ℬ] (h : Module.IsModuleCoalgebra 𝒜 ℬ) {i j : ℤ} {a a' a'' : A} {x x' : B}
    (x'' : B) (ha : comul (R := R) a = a' ⊗ₜ a'') (hx : comul (R := R) x = x' ⊗ₜ x'')
    (ha'' : a'' ∈ 𝒜 j) (hx' : x' ∈ ℬ i) :
    comul (R := R) (a • x) = ((-1 : ℤˣ) ^ (i * j)) • ((a' • x') ⊗ₜ (a'' • x'')) := by
  rw [h.comul_smul, hx, diagonalAction_tmul ℬ 𝒜 x'' ha ha'' hx']

/-- **Elements of degree `0` act on a module coalgebra by maps that preserve degrees.**
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
theorem IsModuleCoalgebra.smul_mem_of_mem_zero {A : Type*} [Ring A] [Algebra R A] [Coalgebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {B : Type*} [AddCommGroup B] [Module R B]
    [Coalgebra R B] [Module A B] [IsScalarTower R A B] {ℬ : ℤ → Submodule R B}
    [GradedCoalgebra ℬ] (h : Module.IsModuleCoalgebra 𝒜 ℬ) {j : ℤ} {a : A} {x : B} (ha : a ∈ 𝒜 0)
    (hx : x ∈ ℬ j) : a • x ∈ ℬ j :=
  zero_add j ▸ h.smul_mem ha hx

/-- **The coefficients of a coaction preserve degrees** if the coalgebra has degree `0`.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
theorem IsGraded.lid_rTensor_coact_mem {A B : Type*} [Ring A] [Algebra R A] [Coalgebra R A]
    {𝒜 : ℤ → Submodule R A} [Decomposition 𝒜] (h𝒜 : 𝒜 0 = ⊤) [AddCommGroup B] [Module R B]
    {ℬ : ℤ → Submodule R B} {U : LeftComodule R A B} (h : U.IsGraded 𝒜 ℬ) (f : A →ₗ[R] R) {n : ℤ}
    {x : B} (hx : x ∈ ℬ n) : TensorProduct.lid R B (f.rTensor B (U.coact x)) ∈ ℬ n := by
  suffices (⨆ (ij : ℤ × ℤ) (_ : ij.1 + ij.2 = n),
      Submodule.map₂ (TensorProduct.mk R A B) (𝒜 ij.1) (ℬ ij.2)) ≤
      (ℬ n).comap ((TensorProduct.lid R B).toLinearMap ∘ₗ f.rTensor B) from this (h n x hx)
  refine iSup₂_le fun ij hij => Submodule.map₂_le.2 fun a ha b hb => ?_
  rcases eq_or_ne ij.1 0 with h0 | h0
  · rw [h0, zero_add] at hij
    exact Submodule.smul_mem _ _ (hij ▸ hb)
  · rw [eq_zero_of_mem 𝒜 h𝒜 h0 ha, map_zero]
    exact zero_mem _

/-- The regular comodule of a graded bialgebra concentrated in degree `0` is a comodule algebra:
`Δ(x y) = Δx Δy` and `Δ 1 = 1 ⊗ 1`.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
theorem isComoduleAlgebra_self {A : Type*} [Ring A] [Bialgebra R A] (𝒜 : ℤ → Submodule R A)
    [GradedBialgebra 𝒜] (h𝒜 : 𝒜 0 = ⊤) :
    LeftComodule.IsComoduleAlgebra 𝒜 𝒜 (LeftComodule.self R A) where
  isGraded := GradedCoalgebra.comul_mem
  coact_mul x y := by
    have hvw (v w : A ⊗[R] A) : (LinearMap.mul' R A).lTensor A
        ((LinearMap.mul' R A).rTensor (A ⊗[R] A)
          (TensorProduct.koszulTensorTensorTensorComm 𝒜 𝒜 (v ⊗ₜ w))) = v * w := by
      induction v using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero, zero_mul]
      | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu', add_mul]
      | tmul x' x'' =>
        induction w using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, mul_zero]
        | add u u' hu hu' => simp only [tmul_add, map_add, hu, hu', mul_add]
        | tmul y' y'' =>
          rw [koszulTensorTensorTensorComm_tmul_of_mem_zero 𝒜 𝒜 x' x'' y''
            (h𝒜 ▸ Submodule.mem_top)]
          simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
            Algebra.TensorProduct.tmul_mul_tmul]
    rw [LeftComodule.diagonalCoact, LinearMap.comp_apply, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, hvw]
    exact Bialgebra.comul_mul x y
  coact_one := Bialgebra.comul_one.trans Algebra.TensorProduct.one_def

/-- The comodule-algebra law on homogeneous elements carries the Koszul sign: if `ν x = a ⊗ m`,
`ν y = b ⊗ y'` with `m ∈ B_i`, `b ∈ A_j`, then `ν(x y) = (-1)^{ij} (a b) ⊗ (m y')`.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
theorem IsComoduleAlgebra.coact_mul_of_mem {A : Type*} [Ring A] [Algebra R A] [Coalgebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedCoalgebra 𝒜] {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {U : LeftComodule R A B}
    (h : LeftComodule.IsComoduleAlgebra 𝒜 ℬ U) {i j : ℤ} {x y m y' : B} {a b : A}
    (hx : U.coact x = a ⊗ₜ m) (hy : U.coact y = b ⊗ₜ y') (hm : m ∈ ℬ i) (hb : b ∈ 𝒜 j) :
    U.coact (x * y) = ((-1 : ℤˣ) ^ (j * i)) • ((a * b) ⊗ₜ (m * y')) := by
  rw [h.coact_mul, diagonalCoact_tmul ℬ 𝒜 U U hx hy hm hb, map_zsmul_unit, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply]

/-- The trivial comodule `ν x = 1 ⊗ x` on a graded coalgebra `B`, over a graded bialgebra, is a
comodule coalgebra.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
theorem isComoduleCoalgebra_trivial {A : Type*} [Ring A] [Bialgebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedBialgebra 𝒜] {B : Type*} [AddCommGroup B] [Module R B]
    [Coalgebra R B] (ℬ : ℤ → Submodule R B) [GradedCoalgebra ℬ] :
    LeftComodule.IsComoduleCoalgebra 𝒜 ℬ (LeftComodule.trivial B (1 : GroupLike R A)) where
  isGraded n _ hx := Submodule.mem_iSup_of_mem (0, n) (Submodule.mem_iSup_of_mem (zero_add n)
    (Submodule.apply_mem_map₂ _ SetLike.GradedOne.one_mem hx))
  diagonalCoact_comul x := by
    have hw (w : B ⊗[R] B) : LeftComodule.diagonalCoact ℬ 𝒜
        (LeftComodule.trivial B (1 : GroupLike R A)) (LeftComodule.trivial B 1) w =
        (1 : A) ⊗ₜ w := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, tmul_zero]
      | add u v hu hv => rw [map_add, hu, hv, tmul_add]
      | tmul x' x'' =>
        simp only [LeftComodule.diagonalCoact, LeftComodule.trivial, LinearMap.comp_apply,
          TensorProduct.map_tmul, TensorProduct.mk_apply, GroupLike.val_one, LinearEquiv.coe_coe,
          koszulTensorTensorTensorComm_tmul_of_mem_zero ℬ 𝒜 (1 : A) x' x''
            SetLike.GradedOne.one_mem,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one]
    rw [hw]
    rfl
  lTensor_counit _ := rfl

/-- The comodule-coalgebra law on homogeneous elements carries the Koszul sign: if
`Δ x = x' ⊗ x''`, `ν x' = a ⊗ m` and `ν x'' = b ⊗ p'` with `m ∈ B_i`, `b ∈ A_j`, then
`(id ⊗ Δ)(ν x) = (-1)^{ij} (a b) ⊗ m ⊗ p'`.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
theorem IsComoduleCoalgebra.lTensor_comul_coact_of_mem {A : Type*} [Ring A] [Algebra R A]
    [Coalgebra R A] {𝒜 : ℤ → Submodule R A} [GradedCoalgebra 𝒜] {B : Type*} [AddCommGroup B]
    [Module R B] [Coalgebra R B] {ℬ : ℤ → Submodule R B} [GradedCoalgebra ℬ]
    {U : LeftComodule R A B} (h : LeftComodule.IsComoduleCoalgebra 𝒜 ℬ U) {i j : ℤ}
    {x x' x'' m p' : B} {a b : A} (hx : comul (R := R) x = x' ⊗ₜ x'')
    (hx' : U.coact x' = a ⊗ₜ m) (hx'' : U.coact x'' = b ⊗ₜ p') (hm : m ∈ ℬ i) (hb : b ∈ 𝒜 j) :
    (comul (R := R) (A := B)).lTensor A (U.coact x) =
      ((-1 : ℤˣ) ^ (j * i)) • ((a * b) ⊗ₜ (m ⊗ₜ p')) := by
  rw [← h.diagonalCoact_comul, hx, diagonalCoact_tmul ℬ 𝒜 U U hx' hx'' hm hb]

end Structures

end GradedModuleSanity

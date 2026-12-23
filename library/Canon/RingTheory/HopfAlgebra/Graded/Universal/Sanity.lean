import Canon.RingTheory.HopfAlgebra.Graded.Universal
import Mathlib.Algebra.Algebra.Prod
import Mathlib.RingTheory.Finiteness.Basic
import Canon.RingTheory.Bialgebra.CommMon
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Prod

open TensorProduct Coalgebra GradedAlgebra
open scoped DirectSum

namespace UniversalHopfSanity

section Triv

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The grading of `M` concentrated in degree `0`. -/
def triv : ℕ → Submodule R M := fun n => if n = 0 then ⊤ else ⊥

variable {R M}

/-- Everything has degree `0`. -/
theorem mem_triv_zero (m : M) : m ∈ triv R M 0 := by simp [triv]

/-- Nothing nonzero has positive degree. -/
theorem eq_zero_of_mem_triv {n : ℕ} (hn : n ≠ 0) {m : M} (h : m ∈ triv R M n) : m = 0 := by
  simpa [triv, hn] using h

variable (R M) in
/-- The decomposition `M = M_0`. -/
noncomputable def trivDecompose : M →ₗ[R] ⨁ n, triv R M n :=
  DirectSum.lof R ℕ (fun n => triv R M n) 0 ∘ₗ
    LinearMap.codRestrict (triv R M 0) LinearMap.id fun m => mem_triv_zero m

/-- The decomposition of the grading concentrated in degree `0`. -/
noncomputable instance trivDecomposition : DirectSum.Decomposition (triv R M) where
  decompose' := trivDecompose R M
  left_inv m := by
    simp [trivDecompose, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      obtain ⟨y, hy⟩ := y
      rcases eq_or_ne i 0 with rfl | hi
      · simp [trivDecompose, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
        rfl
      · obtain rfl := eq_zero_of_mem_triv hi hy
        simp
        exact (map_zero (DirectSum.of (fun n => triv R M n) i)).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {A : Type*} [Semiring A] [Algebra R A]

/-- An algebra concentrated in degree `0` is graded. -/
noncomputable instance trivGradedAlgebra : GradedAlgebra (triv R A) where
  one_mem := mem_triv_zero 1
  mul_mem := by
    intro i j a b ha hb
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · rw [zero_add]; exact mem_triv_zero _
      · rw [eq_zero_of_mem_triv hj hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_triv hi ha, zero_mul]; exact zero_mem _
  decompose' := trivDecompose R A
  left_inv := (trivDecomposition (R := R) (M := A)).left_inv
  right_inv := (trivDecomposition (R := R) (M := A)).right_inv

end Triv

/-- The Koszul swap on homogeneous tensors. -/
theorem internalGradedComm_tmul {R ι C D : Type*} [CommRing R] [CommSemiring ι]
    [Module ι (Additive ℤˣ)] [DecidableEq ι] [AddCommGroup C] [Module R C] [AddCommGroup D]
    [Module R D] (𝒞 : ι → Submodule R C) (𝒟 : ι → Submodule R D) [DirectSum.Decomposition 𝒞]
    [DirectSum.Decomposition 𝒟] {i j : ι} {c : C} {d : D} (hc : c ∈ 𝒞 i) (hd : d ∈ 𝒟 j) :
    TensorProduct.internalGradedComm 𝒞 𝒟 (c ⊗ₜ d) = ((-1 : ℤˣ) ^ (j * i)) • (d ⊗ₜ c) := by
  simp only [TensorProduct.internalGradedComm, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hc,
    DirectSum.decompose_of_mem _ hd]
  rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, TensorProduct.gradedComm_of_tmul_of]
  simp only [map_zsmul_unit, TensorProduct.congr_symm_tmul,
    DirectSum.decomposeLinearEquiv_symm_apply, DirectSum.lof_eq_of, DirectSum.decompose_symm_of]

/-- In degree `0` the Koszul swap is the unsigned swap. -/
theorem internalGradedComm_triv (R C D : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] :
    TensorProduct.internalGradedComm (triv R C) (triv R D) = TensorProduct.comm R C D := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun c d => ?_)
  simp only [LinearEquiv.coe_coe]
  rw [internalGradedComm_tmul _ _ (mem_triv_zero c) (mem_triv_zero d), TensorProduct.comm_tmul]
  simp

/-- A commutative algebra in degree `0` is graded-commutative. -/
theorem isGradedComm_triv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    GradedAlgebra.IsGradedComm (triv R A) := by
  have key : ∀ a b : A, GradedTensorProduct.comm (triv R A) (triv R A)
      (GradedTensorProduct.of R _ _ (a ⊗ₜ b)) = GradedTensorProduct.of R _ _ (b ⊗ₜ a) := by
    intro a b
    rw [show GradedTensorProduct.of R (triv R A) (triv R A) (a ⊗ₜ b) =
      (((⟨a, mem_triv_zero a⟩ : triv R A 0) : A) ᵍ⊗ₜ[R]
        ((⟨b, mem_triv_zero b⟩ : triv R A 0) : A)) from rfl,
      GradedTensorProduct.comm_coe_tmul_coe]
    simp
  refine ⟨fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [key, LinearEquiv.symm_apply_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A cocommutative coalgebra in degree `0` is graded-cocommutative. -/
theorem isGradedCocomm_triv (R C : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [Coalgebra R C] [Coalgebra.IsCocomm R C] : GradedCoalgebra.IsGradedCocomm (triv R C) :=
  ⟨fun c => by
    rw [internalGradedComm_triv]; exact LinearMap.congr_fun Coalgebra.IsCocomm.comm_comp_comul c⟩

section Hopf

variable (R : Type) [CommRing R]

/-- Degenerate case: `R` in degree `0`, with `Δ r = 1 ⊗ r` and `ε = id`, is a Hopf algebra of the
standing category (the unit object).
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem isConnectedHopf_self : IsConnectedHopf (triv R R) where
  free n := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [show triv R R 0 = ⊤ by simp [triv]]
      exact Module.Free.of_equiv Submodule.topEquiv.symm
    · rw [show triv R R n = ⊥ by simp [triv, hn]]
      infer_instance
  finite n := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [show triv R R 0 = ⊤ by simp [triv]]
      infer_instance
    · rw [show triv R R n = ⊥ by simp [triv, hn]]
      infer_instance
  connected a _ := ⟨a, rfl⟩
  comul_mem n a ha := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Submodule.mem_iSup_of_mem (⟨(0, 0), rfl⟩ : {ij : ℕ × ℕ // ij.1 + ij.2 = 0})
        (Submodule.apply_mem_map₂ (TensorProduct.mk R R R) (mem_triv_zero 1) (mem_triv_zero a))
    · rw [eq_zero_of_mem_triv hn ha, map_zero]; exact zero_mem _
  counit_eq_zero n hn a ha := by rw [eq_zero_of_mem_triv hn ha, map_zero]
  counit_one := rfl
  counit_mul _ _ := rfl
  comul_one := rfl
  comul_mul a b := by
    have key : ∀ c : R, GradedTensorProduct.of R (triv R R) (triv R R) (comul c) =
        algebraMap R _ c := fun c => by rw [GradedTensorProduct.algebraMap_def']; rfl
    rw [key, key, key, map_mul]
  isGradedComm := isGradedComm_triv R R
  isGradedCocomm := isGradedCocomm_triv R R

/-- Non-instance: `ℤ × ℤ` in degree `0` (functions on two points, the product coalgebra) is not a
Hopf algebra of the standing category: its degree-`0` part is not `ℤ · 1`.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem not_isConnectedHopf_prod : ¬ IsConnectedHopf (triv ℤ (ℤ × ℤ)) := by
  intro h
  obtain ⟨r, hr⟩ := h.connected (0, 1) (mem_triv_zero _)
  simp [Prod.ext_iff] at hr
  omega

/-- `R` is a universal enveloping Hopf algebra of any coalgebra `C = R e` spanned by a degree-`0`
element `e` with `i e = 1`: every coalgebra map `f : C → B` is `c ↦ i(c) · 1`.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem isUniversalEnvelopingHopf_of_ring {C : Type} [AddCommGroup C] [Module R C]
    [CoalgebraStruct R C] (𝒞 : ℕ → Submodule R C) (i : C →ₗc[R] R) (e : C) (he : e ∈ 𝒞 0)
    (hie : i e = 1) (hc : ∀ c, c = i c • e) (hi : ∀ n, ∀ c ∈ 𝒞 n, i c ∈ triv R R n) :
    IsUniversalEnvelopingHopf (triv R R) 𝒞 i := by
  refine ⟨isConnectedHopf_self R, hi, ?_⟩
  intro B _ _ _ ℬ _ hB f hf
  obtain ⟨r, hr⟩ := hB.connected (f e) (hf 0 e he)
  have hce : counit (R := R) (f e) = 1 := (CoalgHomClass.counit_comp_apply f e).trans
    ((CoalgHomClass.counit_comp_apply i e).symm.trans (congrArg (counit (R := R) (A := R)) hie))
  have hr1 : r = 1 := by
    have h := hce
    rw [← hr, Algebra.algebraMap_eq_smul_one, map_smul, hB.counit_one, smul_eq_mul, mul_one] at h
    exact h
  have h1 : f e = 1 := by rw [← hr, hr1, map_one]
  have hf' : ∀ c, f c = algebraMap R B (i c) := fun c => by
    conv_lhs => rw [hc c]
    rw [map_smul, h1, Algebra.algebraMap_eq_smul_one]
  let g : R →ₗc[R] B :=
    { toLinearMap := Algebra.linearMap R B
      counit_comp := LinearMap.ext_ring (by simp [hB.counit_one])
      map_comp_comul := LinearMap.ext_ring (by simp [hB.comul_one]) }
  refine ⟨g, ⟨⟨map_one (algebraMap R B), map_mul (algebraMap R B), fun n a ha => ?_⟩, ?_⟩, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact SetLike.algebraMap_mem_graded ℬ a
    · rw [eq_zero_of_mem_triv hn ha, map_zero]; exact zero_mem _
  · exact CoalgHom.ext fun c => (hf' c).symm
  · rintro g' ⟨⟨h1', -, -⟩, -⟩
    refine CoalgHom.ext fun s => ?_
    have hs : g' s = s • g' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    show g' s = algebraMap R B s
    rw [hs, h1', Algebra.algebraMap_eq_smul_one]

/-- Test (May–Ponto, Definition 21.4.6(i)): for the trivial coalgebra `C = R`, `LC = R`, with
`i = id`.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem isUniversalEnvelopingHopf_ring :
    IsUniversalEnvelopingHopf (triv R R) (triv R R) (CoalgHom.id R R) :=
  isUniversalEnvelopingHopf_of_ring R (triv R R) (CoalgHom.id R R) 1 (mem_triv_zero 1) rfl
    (fun c => (mul_one c).symm) (fun _ _ hc => hc)

/-- Non-instance: no coalgebra map into `ℤ × ℤ` makes it a universal enveloping Hopf algebra, since
`ℤ × ℤ` is not a Hopf algebra of the standing category.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem not_isUniversalEnvelopingHopf_prod (i : ℤ →ₗc[ℤ] ℤ × ℤ) :
    ¬ IsUniversalEnvelopingHopf (triv ℤ (ℤ × ℤ)) (triv ℤ ℤ) i :=
  fun h => not_isConnectedHopf_prod h.1

/-- `R` is a universal covering Hopf algebra of any algebra `A` concentrated in degree `0` and
receiving `p : R → A`: the only Hopf map `B → R` is the counit, and a graded `f : B → A` is
`p ∘ ε`.
Catalogue: ht-def-universal-covering-hopf-algebra. -/
theorem isUniversalCoveringHopf_of_ring {A : Type} [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    (p : R →ₐ[R] A) (hA : ∀ n, n ≠ 0 → ∀ a ∈ 𝒜 n, a = 0)
    (hp : ∀ n, ∀ a ∈ triv R R n, p a ∈ 𝒜 n) : IsUniversalCoveringHopf (triv R R) 𝒜 p := by
  refine ⟨isConnectedHopf_self R, hp, ?_⟩
  intro B _ _ _ ℬ _ hB f hf
  have hcr : ∀ r : R, counit (R := R) (algebraMap R B r) = r := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hB.counit_one, smul_eq_mul, mul_one]
  have key : ∀ b, f b = p (counit (R := R) b) := by
    intro b
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp only [map_zero]
    | @homogeneous i m =>
      rcases eq_or_ne i 0 with rfl | hi
      · obtain ⟨r, hr⟩ := hB.connected m m.2
        rw [← hr, hcr, f.commutes]
        exact (p.commutes r).symm
      · rw [hA i hi _ (hf i m m.2), hB.counit_eq_zero i hi m m.2, map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨Coalgebra.counitCoalgHom R B, ⟨⟨hB.counit_one, hB.counit_mul, fun n b hb => ?_⟩,
    fun b => (key b).symm⟩, fun g' _ => Subsingleton.elim _ _⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact mem_triv_zero _
  · show counit (R := R) b ∈ triv R R n
    rw [hB.counit_eq_zero n hn b hb]; exact zero_mem _

/-- Test (May–Ponto, Definition 21.4.6(ii)): for the trivial algebra `A = R`, `MA = R`, with
`p = id`.
Catalogue: ht-def-universal-covering-hopf-algebra. -/
theorem isUniversalCoveringHopf_ring :
    IsUniversalCoveringHopf (triv R R) (triv R R) (AlgHom.id R R) :=
  isUniversalCoveringHopf_of_ring R (triv R R) (AlgHom.id R R)
    (fun _ hn _ ha => eq_zero_of_mem_triv hn ha) (fun _ _ ha => ha)

/-- Non-instance: no algebra map out of `ℤ × ℤ` makes it a universal covering Hopf algebra.
Catalogue: ht-def-universal-covering-hopf-algebra. -/
theorem not_isUniversalCoveringHopf_prod (p : ℤ × ℤ →ₐ[ℤ] ℤ) :
    ¬ IsUniversalCoveringHopf (triv ℤ (ℤ × ℤ)) (triv ℤ ℤ) p :=
  fun h => not_isConnectedHopf_prod h.1

end Hopf

section Trivial

variable (R : Type) [CommRing R] (X : Type) [AddCommGroup X] [Module R X]

/-- The unit `(1, 0)` of `R ⊕ X`. -/
def unitElem : TrivialCoalgebra R X := (1, 0)

/-- The element `(0, x)` of `R ⊕ X`. -/
def ιElem (x : X) : TrivialCoalgebra R X := (0, x)

/-- `(r, x) = r • 1 + ι x`. -/
theorem mk_eq (r : R) (x : X) :
    ((r, x) : TrivialCoalgebra R X) = r • unitElem R X + ιElem R X x :=
  Prod.ext (by show r = r * 1 + 0; rw [mul_one, add_zero])
    (by show x = r • (0 : X) + x; rw [smul_zero, zero_add])

/-- `Δ 1 = 1 ⊗ 1`. -/
theorem comul_unitElem :
    comul (R := R) (unitElem R X) = unitElem R X ⊗ₜ[R] unitElem R X := by
  show (1 : R) • (unitElem R X ⊗ₜ[R] unitElem R X) +
    (ιElem R X 0 ⊗ₜ[R] unitElem R X + unitElem R X ⊗ₜ[R] ιElem R X 0) = _
  rw [show ιElem R X 0 = 0 from rfl, zero_tmul, tmul_zero, add_zero, add_zero, one_smul]

/-- `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
theorem comul_ιElem (x : X) : comul (R := R) (ιElem R X x) =
    ιElem R X x ⊗ₜ[R] unitElem R X + unitElem R X ⊗ₜ[R] ιElem R X x := by
  show (0 : R) • (unitElem R X ⊗ₜ[R] unitElem R X) +
    (ιElem R X x ⊗ₜ[R] unitElem R X + unitElem R X ⊗ₜ[R] ιElem R X x) = _
  rw [zero_smul, zero_add]

/-- `ε 1 = 1`. -/
theorem counit_unitElem : counit (R := R) (unitElem R X) = 1 := rfl

/-- `ε x = 0`. -/
theorem counit_ιElem (x : X) : counit (R := R) (ιElem R X x) = 0 := rfl

/-- Characterisation: the trivial coalgebra `R ⊕ X` is coassociative.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem trivialCoalgebra_coassoc :
    (TensorProduct.assoc R (TrivialCoalgebra R X) (TrivialCoalgebra R X)
        (TrivialCoalgebra R X)).toLinearMap ∘ₗ
      (comul (R := R) (A := TrivialCoalgebra R X)).rTensor _ ∘ₗ comul =
      (comul (R := R) (A := TrivialCoalgebra R X)).lTensor _ ∘ₗ comul := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨r, x⟩ := c
  rw [mk_eq]
  simp only [LinearMap.comp_apply, map_add, map_smul, comul_unitElem, comul_ιElem,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, add_tmul, tmul_add, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, add_assoc]

/-- Characterisation: the counit of the trivial coalgebra is a left counit.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem trivialCoalgebra_rTensor_counit :
    (counit (R := R) (A := TrivialCoalgebra R X)).rTensor _ ∘ₗ comul =
      TensorProduct.mk R R _ 1 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨r, x⟩ := c
  rw [mk_eq]
  simp only [LinearMap.comp_apply, map_add, map_smul, comul_unitElem, comul_ιElem,
    LinearMap.rTensor_tmul, counit_unitElem, counit_ιElem, zero_tmul, zero_add,
    TensorProduct.mk_apply]

/-- Characterisation: the counit of the trivial coalgebra is a right counit.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem trivialCoalgebra_lTensor_counit :
    (counit (R := R) (A := TrivialCoalgebra R X)).lTensor _ ∘ₗ comul =
      (TensorProduct.mk R _ R).flip 1 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨r, x⟩ := c
  rw [mk_eq]
  simp only [LinearMap.comp_apply, map_add, map_smul, comul_unitElem, comul_ιElem,
    LinearMap.lTensor_tmul, counit_unitElem, counit_ιElem, tmul_zero, add_zero,
    LinearMap.flip_apply, TensorProduct.mk_apply, smul_tmul']

/-- The trivial coalgebra `R ⊕ X` is a coalgebra (helper, from the three laws). -/
noncomputable instance trivialCoalgebra : Coalgebra R (TrivialCoalgebra R X) where
  toCoalgebraStruct := inferInstance
  coassoc := trivialCoalgebra_coassoc R X
  rTensor_counit_comp_comul := trivialCoalgebra_rTensor_counit R X
  lTensor_counit_comp_comul := trivialCoalgebra_lTensor_counit R X

/-- Characterisation: a coalgebra map out of the trivial coalgebra `R ⊕ X` sending `1` to `1` sends
every `x ∈ X` to a primitive element.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem trivialCoalgebra_map_primitive {H : Type} [Ring H] [Algebra R H] [Coalgebra R H]
    (j : TrivialCoalgebra R X →ₗc[R] H) (hj : j (unitElem R X) = 1) (x : X) :
    comul (R := R) (j (ιElem R X x)) = j (ιElem R X x) ⊗ₜ 1 + 1 ⊗ₜ j (ιElem R X x) := by
  have h := CoalgHomClass.map_comp_comul_apply j (ιElem R X x)
  rw [comul_ιElem, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul] at h
  simpa [hj] using h.symm

/-- Characterisation: `R` sits in degree `0` of `R ⊕ X`.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem unitElem_mem_grading_zero (𝒳 : ℕ → Submodule R X) :
    unitElem R X ∈ TrivSqZeroExt.grading 𝒳 0 :=
  Submodule.mem_prod.2 ⟨by simp [unitElem], zero_mem _⟩

/-- Characterisation: `X_n` sits in degree `n` of `R ⊕ X`.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem ιElem_mem_grading (𝒳 : ℕ → Submodule R X) {n : ℕ} {x : X} (hx : x ∈ 𝒳 n) :
    ιElem R X x ∈ TrivSqZeroExt.grading 𝒳 n :=
  Submodule.mem_prod.2 ⟨zero_mem _, hx⟩

/-- Non-instance: `1 = (1, 0)` does not have degree `1` in `R ⊕ X`.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem unitElem_not_mem_grading_one :
    unitElem ℤ PUnit ∉ TrivSqZeroExt.grading (fun _ : ℕ => (⊥ : Submodule ℤ PUnit)) 1 := by
  intro h
  have h1 := (Submodule.mem_prod.1 h).1
  simp [unitElem] at h1

/-- Characterisation: in `LX` every `x ∈ X` is primitive (`i(1) = 1` by connectedness).
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem IsFreeHopfOn.comul_ιElem {H : Type} [Ring H] [Algebra R H] [Coalgebra R H]
    (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (𝒳 : ℕ → Submodule R X)
    (i : TrivialCoalgebra R X →ₗc[R] H) (h : IsFreeHopfOn ℋ 𝒳 i) (x : X) :
    comul (R := R) (i (ιElem R X x)) = i (ιElem R X x) ⊗ₜ 1 + 1 ⊗ₜ i (ιElem R X x) := by
  obtain ⟨hH, hi, -⟩ := h
  have he : i (unitElem R X) = 1 := by
    obtain ⟨r, hr⟩ := hH.connected _ (hi 0 _ (unitElem_mem_grading_zero R X 𝒳))
    have hc : counit (R := R) (i (unitElem R X)) = 1 := CoalgHomClass.counit_comp_apply i _
    rw [← hr, Algebra.algebraMap_eq_smul_one, map_smul, hH.counit_one, smul_eq_mul,
      mul_one] at hc
    rw [← hr, hc, map_one]
  exact trivialCoalgebra_map_primitive R X i he x

/-- Degenerate case `X = 0`: `L0 = R`, with `i = ε : R ⊕ 0 → R`.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem isFreeHopfOn_punit :
    IsFreeHopfOn (triv R R) (fun _ : ℕ => (⊥ : Submodule R PUnit))
      (Coalgebra.counitCoalgHom R (TrivialCoalgebra R PUnit)) := by
  unfold GradedAlgebra.IsFreeHopfOn
  intro 𝒞
  refine isUniversalEnvelopingHopf_of_ring R 𝒞 _ (unitElem R PUnit)
    (unitElem_mem_grading_zero R PUnit _) rfl ?_ ?_
  · rintro ⟨r, x⟩
    exact Prod.ext (mul_one r).symm (Subsingleton.elim _ _)
  · rintro n ⟨r, x⟩ hc
    rcases eq_or_ne n 0 with rfl | hn
    · exact mem_triv_zero _
    · have h1 : r ∈ (⊥ : Submodule R R) := by simpa [hn] using (Submodule.mem_prod.1 hc).1
      rw [(Submodule.mem_bot R).1 h1]
      exact zero_mem _

/-- Characterisation: for `MX`, `p` followed by the projection `R ⊕ X → R` is the counit.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem IsCofreeHopfOn.fst_apply {H : Type} [Ring H] [Algebra R H] [Coalgebra R H]
    (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] [Module Rᵐᵒᵖ X] [IsCentralScalar R X]
    (𝒳 : ℕ → Submodule R X) (p : H →ₐ[R] TrivSqZeroExt R X) (h : IsCofreeHopfOn ℋ 𝒳 p)
    (a : H) : (p a).1 = counit (R := R) a := by
  obtain ⟨hH, hp, -⟩ := h
  induction a using DirectSum.Decomposition.inductionOn ℋ with
  | zero =>
    simp only [map_zero]
    rfl
  | @homogeneous n m =>
    rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨r, hr⟩ := hH.connected m m.2
      rw [← hr, p.commutes, Algebra.algebraMap_eq_smul_one (A := H), map_smul, hH.counit_one,
        smul_eq_mul, mul_one]
      rfl
    · have h1 : (p m).1 ∈ (⊥ : Submodule R R) := by
        simpa [hn] using (Submodule.mem_prod.1 (hp n m m.2)).1
      rw [(Submodule.mem_bot R).1 h1, hH.counit_eq_zero n hn m m.2]
  | add x y hx hy =>
    exact (congrArg Prod.fst (map_add p x y)).trans ((congrArg₂ (· + ·) hx hy).trans
      (map_add (counit (R := R) (A := H)) x y).symm)

/-- Degenerate case `X = 0`: `M0 = R`, with `p = η : R → R ⊕ 0`.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
theorem isCofreeHopfOn_punit :
    IsCofreeHopfOn (triv R R) (fun _ : ℕ => (⊥ : Submodule R PUnit.{1}))
      (Algebra.ofId R (TrivSqZeroExt R PUnit.{1})) := by
  unfold GradedAlgebra.IsCofreeHopfOn
  refine isUniversalCoveringHopf_of_ring (A := TrivSqZeroExt R PUnit.{1}) R
    (TrivSqZeroExt.grading _) _ (fun n hn a ha => ?_) (fun n a ha => ?_)
  · have h1 : a.1 ∈ (⊥ : Submodule R R) := by simpa [hn] using (Submodule.mem_prod.1 ha).1
    exact Prod.ext ((Submodule.mem_bot R).1 h1) (Subsingleton.elim _ _)
  · rcases eq_or_ne n 0 with rfl | hn
    · exact Submodule.mem_prod.2 ⟨by simp, by simp⟩
    · rw [eq_zero_of_mem_triv hn ha, map_zero]; exact zero_mem _

/-- Degenerate case `X = 0`: `M0 = L0 = LM0 = ML0 = R` with `p_X = η`, `i_X = ε`, `i = p = id`,
and `λ = id_R`.
Catalogue: ht-con-comparison-morphism-between-the-free-on-cofree-and-cofree-on. -/
theorem isFreeCofreeComparison_zero :
    IsFreeCofreeComparison (fun _ : ℕ => (⊥ : Submodule R PUnit.{1})) (triv R R) (triv R R)
      (triv R R) (triv R R) (Algebra.ofId R (TrivSqZeroExt R PUnit.{1}))
      (Coalgebra.counitCoalgHom R (TrivialCoalgebra R PUnit.{1})) (CoalgHom.id R R)
      (AlgHom.id R R) (CoalgHom.id R R) where
  eq_bot := rfl
  isCofreeHopfOn := isCofreeHopfOn_punit R
  isFreeHopfOn := isFreeHopfOn_punit R
  isUniversalEnvelopingHopf := isUniversalEnvelopingHopf_ring R
  isUniversalCoveringHopf := isUniversalCoveringHopf_ring R
  map_one := rfl
  map_mul _ _ := rfl
  map_mem _ _ h := h
  comp_eq _ := rfl
  unique _ _ h := h

end Trivial

section Comparison

variable {R X M L LM ML : Type} [CommRing R] [AddCommGroup X] [Module R X] [Module Rᵐᵒᵖ X]
  [IsCentralScalar R X] [Ring M] [Algebra R M] [Coalgebra R M] [Ring L] [Algebra R L]
  [Coalgebra R L] [Ring LM] [Algebra R LM] [Coalgebra R LM] [Ring ML] [Algebra R ML]
  [Coalgebra R ML] {𝒳 : ℕ → Submodule R X} {ℳ : ℕ → Submodule R M} [GradedAlgebra ℳ]
  {ℒ : ℕ → Submodule R L} [GradedAlgebra ℒ] {𝒮 : ℕ → Submodule R LM} [GradedAlgebra 𝒮]
  {𝒯 : ℕ → Submodule R ML} [GradedAlgebra 𝒯] {pX : M →ₐ[R] TrivSqZeroExt R X}
  {iX : TrivialCoalgebra R X →ₗc[R] L} {i : M →ₗc[R] LM} {p : ML →ₐ[R] L} {l l' : LM →ₗc[R] ML}

/-- The composite of a unital multiplicative coalgebra map with a morphism of algebras. -/
def compAlgHom (p : ML →ₐ[R] L) (l : LM →ₗc[R] ML) (h1 : l 1 = 1)
    (hm : ∀ a b, l (a * b) = l a * l b) : LM →ₐ[R] L :=
  AlgHom.ofLinearMap (p.toLinearMap ∘ₗ l.toLinearMap)
    ((congrArg p h1).trans (map_one p)) fun a b => (congrArg p (hm a b)).trans (map_mul p _ _)

/-- **The comparison morphism is unique.**
Catalogue: ht-con-comparison-morphism-between-the-free-on-cofree-and-cofree-on. -/
theorem IsFreeCofreeComparison.eq
    (h : IsFreeCofreeComparison 𝒳 ℳ ℒ 𝒮 𝒯 pX iX i p l)
    (h' : IsFreeCofreeComparison 𝒳 ℳ ℒ 𝒮 𝒯 pX iX i p l') : l = l' := by
  have hf : ∀ n, ∀ a ∈ 𝒮 n, compAlgHom p l h.map_one h.map_mul a ∈ ℒ n := fun n a ha =>
    h.isUniversalCoveringHopf.2.1 n _ (h.map_mem n a ha)
  refine (h.isUniversalCoveringHopf.2.2 LM 𝒮 h.isUniversalEnvelopingHopf.1 _ hf).unique
    ⟨⟨h.map_one, h.map_mul, h.map_mem⟩, fun _ => rfl⟩
    ⟨⟨h'.map_one, h'.map_mul, h'.map_mem⟩, fun b => ?_⟩
  exact h.unique (compAlgHom p l' h'.map_one h'.map_mul)
    (fun n a ha => h.isUniversalCoveringHopf.2.1 n _ (h'.map_mem n a ha)) h'.comp_eq b

/-- Where `MX` generates the algebra `LMX`, as it does in the source's construction, a morphism of
algebras that extends `i_X ∘ p_X` is `p ∘ λ`: the last condition of the definition follows from the
others.
Catalogue: ht-con-comparison-morphism-between-the-free-on-cofree-and-cofree-on. -/
theorem eq_comp_of_adjoin_eq_top (hi : Algebra.adjoin R (Set.range i) = ⊤) (h1 : l 1 = 1)
    (hm : ∀ a b, l (a * b) = l a * l b) (hl : ∀ m, p (l (i m)) = iX (pX m)) (μ : LM →ₐ[R] L)
    (hμ : ∀ m, μ (i m) = iX (pX m)) (a : LM) : μ a = p (l a) := by
  have h : μ = compAlgHom p l h1 hm := AlgHom.ext_of_adjoin_eq_top hi (by
    rintro _ ⟨m, rfl⟩
    exact (hμ m).trans (hl m).symm)
  exact DFunLike.congr_fun h a

end Comparison

end UniversalHopfSanity

namespace UniversalHopfSanity.Exterior

open scoped TensorProduct DirectSum
open TensorProduct

/-- The underlying algebra `ℚ[x]/(x²)` of `Λ[x]`. -/
abbrev E : Type := TrivSqZeroExt ℚ ℚ

/-- The generator `x = (0, 1)`. -/
def x : E := TrivSqZeroExt.inr 1

@[simp] theorem fst_x : x.fst = 0 := rfl
@[simp] theorem snd_x : x.snd = 1 := rfl
@[simp] theorem fst_one' : (1 : E).fst = 1 := rfl
@[simp] theorem snd_one' : (1 : E).snd = 0 := rfl

/-- `x` is a nonzero element of degree `1`: `Λ[x]` is not concentrated in degree `0`. -/
theorem x_ne_zero : x ≠ 0 := fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)

/-- `x² = 0`. -/
theorem x_mul_x : x * x = 0 := by
  ext <;> simp [x]

/-- `v = v₀ • 1 + v₁ • x`. -/
theorem E_eq (v : E) : v = v.fst • (1 : E) + v.snd • x := by
  ext <;> simp [x]

/-- Linear maps out of `Λ[x]` agree if they agree on `1` and `x`. -/
theorem E_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : E →ₗ[ℚ] M}
    (h1 : f 1 = g 1) (hx : f x = g x) : f = g :=
  LinearMap.ext fun v => by rw [E_eq v, map_add, map_add, map_smul, map_smul, map_smul,
    map_smul, h1, hx]

/-- Linear maps out of `Λ[x] ⊗ Λ[x]` agree if they agree on the four basic tensors. -/
theorem E_tensor_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : E ⊗[ℚ] E →ₗ[ℚ] M}
    (h11 : f (1 ⊗ₜ 1) = g (1 ⊗ₜ 1)) (h1x : f (1 ⊗ₜ x) = g (1 ⊗ₜ x))
    (hx1 : f (x ⊗ₜ 1) = g (x ⊗ₜ 1)) (hxx : f (x ⊗ₜ x) = g (x ⊗ₜ x)) : f = g :=
  TensorProduct.ext' fun a b => by
    rw [E_eq a, E_eq b]
    simp only [add_tmul, tmul_add, ← smul_tmul', tmul_smul, map_add, map_smul, h11, h1x, hx1, hxx]

/-- Degree `n` of `Λ[x]`: `ℚ · 1` in degree `0`, `ℚ · x` in degree `1`, zero above. -/
def gr (n : ℕ) : Submodule ℚ E where
  carrier := {v | (n ≠ 0 → v.fst = 0) ∧ (n ≠ 1 → v.snd = 0)}
  add_mem' {v w} hv hw := ⟨fun h => by simp [hv.1 h, hw.1 h], fun h => by simp [hv.2 h, hw.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' r v hv := ⟨fun h => by simp [hv.1 h], fun h => by simp [hv.2 h]⟩

theorem mem_gr {n : ℕ} {v : E} : v ∈ gr n ↔ (n ≠ 0 → v.fst = 0) ∧ (n ≠ 1 → v.snd = 0) := Iff.rfl

theorem one_mem_gr : (1 : E) ∈ gr 0 := ⟨fun h => absurd rfl h, fun _ => rfl⟩

theorem x_mem_gr : x ∈ gr 1 := ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem eq_zero_of_mem_gr {n : ℕ} (hn : 2 ≤ n) {v : E} (hv : v ∈ gr n) : v = 0 := by
  ext
  · exact hv.1 (by omega)
  · exact hv.2 (by omega)

/-- The projection to degree `0`. -/
noncomputable def p0 : E →ₗ[ℚ] gr 0 :=
  LinearMap.codRestrict (gr 0) (Algebra.linearMap ℚ E ∘ₗ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap)
    fun _ => ⟨fun h => absurd rfl h, fun _ => rfl⟩

/-- The projection to degree `1`. -/
noncomputable def p1 : E →ₗ[ℚ] gr 1 :=
  LinearMap.codRestrict (gr 1) (TrivSqZeroExt.inrHom ℚ ℚ ∘ₗ TrivSqZeroExt.sndHom ℚ ℚ)
    fun _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- The decomposition into degrees. -/
noncomputable def dec : E →ₗ[ℚ] ⨁ n, gr n :=
  DirectSum.lof ℚ ℕ (fun n => gr n) 0 ∘ₗ p0 + DirectSum.lof ℚ ℕ (fun n => gr n) 1 ∘ₗ p1

theorem p0_apply (v : E) : (p0 v : E) = v.fst • (1 : E) := by
  change (Algebra.linearMap ℚ E ∘ₗ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap) v = _
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem p1_apply (v : E) : (p1 v : E) = v.snd • x := by
  change (TrivSqZeroExt.inrHom ℚ ℚ ∘ₗ TrivSqZeroExt.sndHom ℚ ℚ) v = _
  ext <;> simp [x]

theorem dec_of_mem {i : ℕ} {y : E} (hy : y ∈ gr i) :
    dec y = DirectSum.lof ℚ ℕ (fun n => gr n) i ⟨y, hy⟩ := by
  simp only [dec, LinearMap.add_apply, LinearMap.comp_apply]
  rcases i with _ | _ | i
  · have e0 : p0 y = ⟨y, hy⟩ := Subtype.ext (show (p0 y : E) = y by
      rw [p0_apply]; ext <;> simp [hy.2 (by omega)])
    have e1 : p1 y = 0 := Subtype.ext (by rw [p1_apply, hy.2 (by omega)]; simp)
    rw [e0, e1, map_zero, add_zero]
  · have e0 : p0 y = 0 := Subtype.ext (by rw [p0_apply, hy.1 (by omega)]; simp)
    have e1 : p1 y = ⟨y, hy⟩ := Subtype.ext (show (p1 y : E) = y by
      rw [p1_apply]; ext <;> simp [hy.1 (by omega)])
    rw [e0, e1, map_zero, zero_add]
  · obtain rfl := eq_zero_of_mem_gr (by omega) hy
    have e0 : p0 0 = 0 := map_zero _
    have e1 : p1 0 = 0 := map_zero _
    have e2 : (⟨0, hy⟩ : gr (i + 2)) = 0 := rfl
    rw [e0, e1, e2, map_zero, map_zero, map_zero, add_zero]

/-- The decomposition `Λ[x] = ℚ · 1 ⊕ ℚ · x`. -/
noncomputable instance grDecomposition : DirectSum.Decomposition gr :=
  DirectSum.Decomposition.ofLinearMap _ dec
    (by
      refine E_ext ?_ ?_
      · simp only [LinearMap.comp_apply, dec_of_mem one_mem_gr, DirectSum.coeLinearMap_lof,
          LinearMap.id_apply]
      · simp only [LinearMap.comp_apply, dec_of_mem x_mem_gr, DirectSum.coeLinearMap_lof,
          LinearMap.id_apply])
    (by
      refine DirectSum.linearMap_ext _ fun i => ?_
      ext ⟨y, hy⟩ : 1
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_comp]
      exact dec_of_mem hy)

/-- `Λ[x]` is a graded algebra. -/
noncomputable instance grGradedAlgebra : GradedAlgebra gr where
  one_mem := one_mem_gr
  mul_mem i j a b ha hb := by
    rw [mem_gr] at ha hb ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [TrivSqZeroExt.fst_mul]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [hb.1 (by omega), mul_zero]
      · rw [ha.1 (by omega), zero_mul]
    · simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      rcases Nat.lt_or_ge 1 i with hi | hi
      · rw [ha.1 (by omega), ha.2 (by omega)]; ring
      rcases Nat.lt_or_ge 1 j with hj | hj
      · rw [hb.1 (by omega), hb.2 (by omega)]; ring
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · rw [hb.2 (by omega), ha.2 (by omega)]; ring
      · rw [ha.1 (by omega), hb.1 (by omega)]; ring

/-- The coproduct `ψ(r + s x) = r (1 ⊗ 1) + s (x ⊗ 1 + 1 ⊗ x)`: `1` is group-like and `x` is
primitive. -/
noncomputable def cm : E →ₗ[ℚ] E ⊗[ℚ] E :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.smulRight (1 ⊗ₜ 1) +
    (TrivSqZeroExt.sndHom ℚ ℚ).smulRight (x ⊗ₜ 1 + 1 ⊗ₜ x)

/-- The counit: the coefficient of `1`. -/
noncomputable def cu : E →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap

theorem cm_apply (v : E) : cm v = v.fst • ((1 : E) ⊗ₜ[ℚ] (1 : E)) + v.snd • (x ⊗ₜ 1 + 1 ⊗ₜ x) :=
  rfl

@[simp] theorem cm_one : cm 1 = (1 : E) ⊗ₜ[ℚ] (1 : E) := by simp [cm_apply]

@[simp] theorem cm_x : cm x = x ⊗ₜ[ℚ] (1 : E) + (1 : E) ⊗ₜ[ℚ] x := by simp [cm_apply]

@[simp] theorem cu_apply (v : E) : cu v = v.fst := rfl

/-- `Λ[x] = H^*(S¹; ℚ)` as a coalgebra. -/
@[instance_reducible]
noncomputable def exteriorCoalgebra : Coalgebra ℚ E where
  comul := cm
  counit := cu
  coassoc := E_ext (by simp) (by simp [tmul_add, add_tmul, add_assoc])
  rTensor_counit_comp_comul := E_ext (by simp) (by simp)
  lTensor_counit_comp_comul := E_ext (by simp) (by simp)

attribute [local instance] exteriorCoalgebra

/-- `Λ[x]` is finite-dimensional. -/
instance finite_E : Module.Finite ℚ E := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))

theorem tmul_mem_grade {i j n : ℕ} {a b : E} (ha : a ∈ gr i) (hb : b ∈ gr j) (h : i + j = n) :
    a ⊗ₜ[ℚ] b ∈ TensorProduct.grade gr gr n :=
  Submodule.mem_iSup_of_mem (⟨(i, j), h⟩ : {ij : ℕ × ℕ // ij.1 + ij.2 = n})
    (Submodule.apply_mem_map₂ _ ha hb)

/-- `ψ(x) = x ⊗ 1 + 1 ⊗ x` in the graded tensor product `Λ[x] ᵍ⊗ Λ[x]`. -/
noncomputable def X : gr ᵍ⊗[ℚ] gr := GradedTensorProduct.of ℚ gr gr (x ⊗ₜ 1 + 1 ⊗ₜ x)

theorem of_cm (v : E) : GradedTensorProduct.of ℚ gr gr (cm v) = v.fst • 1 + v.snd • X := by
  rw [cm_apply, map_add, map_smul, map_smul]
  rfl

/-- The Koszul sign at work: `ψ(x)² = x ⊗ x - x ⊗ x = 0`. -/
theorem X_mul_X : X * X = 0 := by
  have h1 : ((x ᵍ⊗ₜ[ℚ] (1 : E)) * (x ᵍ⊗ₜ[ℚ] (1 : E)) : gr ᵍ⊗[ℚ] gr) = 0 := by
    have := GradedTensorProduct.tmul_one_mul_coe_tmul gr gr x ⟨x, x_mem_gr⟩ (1 : E)
    rw [this, x_mul_x]
    exact congrArg (GradedTensorProduct.of ℚ gr gr) (TensorProduct.zero_tmul E (1 : E))
  have h2 : ((x ᵍ⊗ₜ[ℚ] (1 : E)) * ((1 : E) ᵍ⊗ₜ[ℚ] x) : gr ᵍ⊗[ℚ] gr) = x ᵍ⊗ₜ[ℚ] x := by
    rw [GradedTensorProduct.tmul_one_mul_one_tmul]
  have h3 : (((1 : E) ᵍ⊗ₜ[ℚ] x) * (x ᵍ⊗ₜ[ℚ] (1 : E)) : gr ᵍ⊗[ℚ] gr) = -(x ᵍ⊗ₜ[ℚ] x) := by
    have := GradedTensorProduct.tmul_coe_mul_coe_tmul gr gr (1 : E) ⟨x, x_mem_gr⟩ ⟨x, x_mem_gr⟩
      (1 : E)
    rw [this, one_mul, mul_one]
    simp [Units.neg_smul]
  have h4 : (((1 : E) ᵍ⊗ₜ[ℚ] x) * ((1 : E) ᵍ⊗ₜ[ℚ] x) : gr ᵍ⊗[ℚ] gr) = 0 := by
    have := GradedTensorProduct.tmul_coe_mul_one_tmul gr gr (1 : E) ⟨x, x_mem_gr⟩ x
    rw [this, x_mul_x]
    exact congrArg (GradedTensorProduct.of ℚ gr gr) (TensorProduct.tmul_zero E (1 : E))
  have hX : X = (x ᵍ⊗ₜ[ℚ] (1 : E)) + ((1 : E) ᵍ⊗ₜ[ℚ] x) := by
    rw [X, map_add]
  rw [hX, add_mul, mul_add, mul_add, h1, h2, h3, h4]
  abel

/-- The Koszul swap on homogeneous elements of `Λ[x] ᵍ⊗ Λ[x]`. -/
theorem comm_of_tmul {i j : ℕ} {a b : E} (ha : a ∈ gr i) (hb : b ∈ gr j) :
    GradedTensorProduct.comm gr gr (GradedTensorProduct.of ℚ gr gr (a ⊗ₜ b)) =
      (-1 : ℤˣ) ^ (j * i) • GradedTensorProduct.of ℚ gr gr (b ⊗ₜ a) :=
  GradedTensorProduct.comm_coe_tmul_coe gr gr ⟨a, ha⟩ ⟨b, hb⟩

end UniversalHopfSanity.Exterior

namespace UniversalHopfSanity

section ExteriorWitness

open Exterior

attribute [local instance] Exterior.exteriorCoalgebra

/-- Inhabitant: the exterior Hopf algebra `Λ[x]` on one primitive generator of degree `1`,
`H^*(S¹; ℚ)`, is a Hopf algebra in the standing category of May–Ponto §21.4: connected,
graded-commutative and graded-cocommutative with the Koszul sign, of finite type. It is not the
unit Hopf algebra: `x ≠ 0` sits in degree `1` (`x_ne_zero`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.6(i).
See more: May, Bialgebras and Hopf algebras, Ch. 2 §4, convention before Definition 4.6.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem isConnectedHopf_ext_prepWitness : GradedAlgebra.IsConnectedHopf gr where
  free _ := inferInstance
  finite _ := inferInstance
  connected a ha := ⟨a.fst, by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, ha.2 (by omega)]⟩
  comul_mem n a ha := by
    change cm a ∈ _
    rw [cm_apply]
    rcases n with _ | _ | n
    · rw [ha.2 (by omega), zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (tmul_mem_grade one_mem_gr one_mem_gr rfl)
    · rw [ha.1 (by omega), zero_smul, zero_add]
      exact Submodule.smul_mem _ _
        (add_mem (tmul_mem_grade x_mem_gr one_mem_gr rfl) (tmul_mem_grade one_mem_gr x_mem_gr rfl))
    · rw [eq_zero_of_mem_gr (by omega) ha]
      simp
  counit_eq_zero n hn a ha := ha.1 hn
  counit_one := rfl
  counit_mul a b := TrivSqZeroExt.fst_mul a b
  comul_one := cm_one
  comul_mul a b := by
    change GradedTensorProduct.of ℚ gr gr (cm (a * b)) =
      GradedTensorProduct.of ℚ gr gr (cm a) * GradedTensorProduct.of ℚ gr gr (cm b)
    rw [of_cm, of_cm, of_cm]
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_mul, mul_add, smul_mul_smul,
      one_mul, mul_one, X_mul_X, smul_zero, add_zero, add_smul]
    rw [mul_comm (TrivSqZeroExt.snd a) (TrivSqZeroExt.fst b)]
    abel
  isGradedComm := ⟨fun t => by
    have key : LinearMap.mul' ℚ E ∘ₗ (GradedTensorProduct.of ℚ gr gr).symm.toLinearMap ∘ₗ
        (GradedTensorProduct.comm gr gr).toLinearMap ∘ₗ
          (GradedTensorProduct.of ℚ gr gr).toLinearMap = LinearMap.mul' ℚ E := by
      refine E_tensor_ext ?_ ?_ ?_ ?_ <;>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply,
        comm_of_tmul one_mem_gr one_mem_gr, comm_of_tmul one_mem_gr x_mem_gr,
        comm_of_tmul x_mem_gr one_mem_gr, comm_of_tmul x_mem_gr x_mem_gr, map_zsmul_unit,
        LinearEquiv.symm_apply_apply, LinearMap.mul'_apply, x_mul_x, mul_one, one_mul,
        mul_zero, pow_zero, one_smul, smul_zero]
    exact LinearMap.congr_fun key t⟩
  isGradedCocomm := ⟨fun c => by
    have key : (TensorProduct.internalGradedComm gr gr).toLinearMap ∘ₗ cm = cm := by
      refine E_ext ?_ ?_ <;>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cm_one, cm_x, map_add,
        UniversalHopfSanity.internalGradedComm_tmul gr gr one_mem_gr one_mem_gr,
        UniversalHopfSanity.internalGradedComm_tmul gr gr one_mem_gr x_mem_gr,
        UniversalHopfSanity.internalGradedComm_tmul gr gr x_mem_gr one_mem_gr,
        mul_zero, zero_mul, pow_zero, one_smul]
      exact add_comm _ _
    exact LinearMap.congr_fun key c⟩

/-- Non-degeneracy of the inhabitant: `Λ[x]` is a Hopf algebra of the standing category with a
nonzero element `x` of degree `1`, so it is not the unit Hopf algebra `R` in degree `0`.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem isConnectedHopf_ext_degree_one_ne_bot :
    IsConnectedHopf gr ∧ gr 1 ≠ ⊥ :=
  ⟨isConnectedHopf_ext_prepWitness, fun h =>
    x_ne_zero ((Submodule.mem_bot ℚ).1 (h ▸ x_mem_gr))⟩

/-- Non-instance: no map `ℚ → Λ[x]` makes `Λ[x]` the universal enveloping Hopf algebra of `ℚ`, as
the identity of `Λ[x]` and the projection to degree `0` agree on `ℚ`.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem not_isUniversalEnvelopingHopf_exterior (i : ℚ →ₗc[ℚ] E) :
    ¬ IsUniversalEnvelopingHopf gr (triv ℚ ℚ) i := by
  rintro ⟨hE, hi, h⟩
  have h1 : i 1 = 1 := by
    obtain ⟨r, hr⟩ := hE.connected _ (hi 0 1 (mem_triv_zero 1))
    have hc : counit (R := ℚ) (i 1) = 1 := CoalgHomClass.counit_comp_apply i 1
    rw [← hr, Algebra.algebraMap_eq_smul_one, map_smul, hE.counit_one, smul_eq_mul,
      mul_one] at hc
    rw [← hr, hc, map_one]
  let u : ℚ →ₗc[ℚ] E :=
    { toLinearMap := Algebra.linearMap ℚ E
      counit_comp := LinearMap.ext_ring (by simp [hE.counit_one])
      map_comp_comul := LinearMap.ext_ring (by simp [hE.comul_one]) }
  have hu (a : E) : (u.comp (Coalgebra.counitCoalgHom ℚ E)) a =
      algebraMap ℚ E (counit (R := ℚ) a) := rfl
  have key := (h E gr hE i hi).unique
    (y₁ := CoalgHom.id ℚ E) (y₂ := u.comp (Coalgebra.counitCoalgHom ℚ E))
    ⟨⟨rfl, fun _ _ => rfl, fun _ _ ha => ha⟩, rfl⟩
    ⟨⟨by rw [hu, hE.counit_one, map_one], fun a b => by rw [hu, hu, hu, hE.counit_mul, map_mul],
      fun n a ha => by
        rw [hu]
        rcases eq_or_ne n 0 with rfl | hn
        · exact SetLike.algebraMap_mem_graded gr _
        · rw [hE.counit_eq_zero n hn a ha, map_zero]
          exact zero_mem _⟩, CoalgHom.ext fun r => by
      have hr : i r = r • i 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [CoalgHom.comp_apply, hu, hr, h1, map_smul, hE.counit_one, smul_eq_mul, mul_one,
        Algebra.algebraMap_eq_smul_one]⟩
  have hx : x = algebraMap ℚ E (counit (R := ℚ) x) := DFunLike.congr_fun key x
  exact x_ne_zero (hx.trans (by rw [hE.counit_eq_zero 1 one_ne_zero x x_mem_gr, map_zero]))

/-- Non-instance: with `Λ[x]` in the places of `LM0 = ℚ` and `ML0 = ℚ` there is no comparison
morphism, although the identity of `Λ[x]` and the projection to degree `0` are both compatible with
the structure maps.
Catalogue: ht-con-comparison-morphism-between-the-free-on-cofree-and-cofree-on. -/
theorem not_isFreeCofreeComparison_exterior (i : ℚ →ₗc[ℚ] E) (p : E →ₐ[ℚ] ℚ) (l : E →ₗc[ℚ] E) :
    ¬ IsFreeCofreeComparison (fun _ : ℕ => (⊥ : Submodule ℚ PUnit.{1})) (triv ℚ ℚ) (triv ℚ ℚ)
      gr gr (Algebra.ofId ℚ (TrivSqZeroExt ℚ PUnit.{1}))
      (Coalgebra.counitCoalgHom ℚ (TrivialCoalgebra ℚ PUnit.{1})) i p l :=
  fun h => not_isUniversalEnvelopingHopf_exterior i h.isUniversalEnvelopingHopf

end ExteriorWitness

/-- Agreement (Hatcher §3.C; May, *Concise*, §4 prose): `GradedHopfAlgebra R 𝒜` matches the
source's definition of a graded Hopf algebra: a connected `ℕ`-graded algebra
`A = ⨁ 𝒜 n` with a coproduct `Δ : A → A ⊗ A`, `Δ 1 = 1 ⊗ 1`, multiplicative for the
Koszul-signed product `(a ⊗ b)(c ⊗ d) = (-1)^{|b||c|} ac ⊗ bd` on `A ⊗ A`, with
`Δ α = α ⊗ 1 + 1 ⊗ α + Σ α'ᵢ ⊗ α''ᵢ` (`|α'ᵢ|, |α''ᵢ| > 0`) in positive degrees.
Catalogue: ht-def-hopf-algebra-6. -/
theorem gradedHopfAlgebra_agreement {R : Type*} [CommRing R] {A : Type*} [NonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (𝒜 : ℕ → Submodule R A) :
    Nonempty (GradedHopfAlgebra R 𝒜) ↔
      (DirectSum.IsInternal 𝒜 ∧ (1 : A) ∈ 𝒜 0 ∧
        (∀ {i j : ℕ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i + j)) ∧
        ∀ a ∈ 𝒜 0, ∃! r : R, r • (1 : A) = a) ∧
      ∃ Δ : A →ₗ[R] A ⊗[R] A, Δ 1 = 1 ⊗ₜ 1 ∧
        (∃ m : A ⊗[R] A →ₗ[R] A ⊗[R] A →ₗ[R] A ⊗[R] A,
          (∀ {i j k l : ℕ} {a b c d : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → c ∈ 𝒜 k → d ∈ 𝒜 l →
            m (a ⊗ₜ b) (c ⊗ₜ d) = (-1 : R) ^ (j * k) • (a * c) ⊗ₜ (b * d)) ∧
          ∀ a b, Δ (a * b) = m (Δ a) (Δ b)) ∧
        ∀ {n : ℕ} {a : A}, 0 < n → a ∈ 𝒜 n →
          Δ a - a ⊗ₜ 1 - 1 ⊗ₜ a ∈ Submodule.span R
            {t | ∃ p q b c, 0 < p ∧ 0 < q ∧ p + q = n ∧ b ∈ 𝒜 p ∧ c ∈ 𝒜 q ∧ t = b ⊗ₜ[R] c} := by
  constructor
  · rintro ⟨H⟩
    exact ⟨⟨H.isInternal, H.one_mem, H.mul_mem, H.connected⟩, H.comul, H.comul_one, H.comul_mul,
      H.comul_sub_mem⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, Δ, h5, h6, h7⟩
    exact ⟨⟨h1, h2, h3, h4, Δ, h5, h6, h7⟩⟩

end UniversalHopfSanity

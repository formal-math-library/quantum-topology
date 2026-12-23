import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.LinkHomology.Soergel.GradedBimodule
import Canon.Other.Proofs.Lemmas.LinkHomology.SymmetricInvariants
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Bott–Samelson bimodules

For a transposition `s = (m, m+1)` of neighbouring variables of `R = k[x₁, …, xₙ]`, with fixed
ring `Rˢ`, the functor `M ↦ R ⊗[Rˢ] M {-1}` is tensoring over `R` with the bimodule
`B_m = R ⊗[Rˢ] R {-1}`; iterating it on `R` gives the Bott–Samelson bimodules.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.LinkHomology

variable {k : Type u} [CommRing k] {n : ℕ}

lemma left_ne_right (m : Fin (n - 1)) : BraidGroup.left m ≠ BraidGroup.right m := by
  simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]

variable (k n) in
/-- The subalgebra of polynomials fixed by the exchange of `x_m` and `x_{m+1}`.

-/
def symmetricInvariants (m : Fin (n - 1)) : Subalgebra k (SoergelRing k n) :=
  AlgHom.equalizer (rename (Equiv.swap (BraidGroup.left m) (BraidGroup.right m))) (AlgHom.id k _)

lemma mem_symmetricInvariants {m : Fin (n - 1)} {f : SoergelRing k n} :
    f ∈ symmetricInvariants k n m ↔ rename (Equiv.swap (BraidGroup.left m) (BraidGroup.right m)) f = f :=
  Iff.rfl

namespace GradedBimodule

variable (M N : GradedBimodule k n)

/-- The left action of `R` on a bimodule. -/
instance : Module (SoergelRing k n) M.carrier :=
  Module.compHom _
    (Algebra.TensorProduct.includeLeft :
      SoergelRing k n →ₐ[k] EnvelopingRing k n).toRingHom

lemma smul_eq_tmul_one_smul (f : SoergelRing k n) (x : M.carrier) :
    f • x = (f ⊗ₜ[k] (1 : SoergelRing k n)) • x := rfl

instance : IsScalarTower k (SoergelRing k n) M.carrier :=
  ⟨fun a f x ↦ by
    rw [smul_eq_tmul_one_smul, smul_eq_tmul_one_smul, ← TensorProduct.smul_tmul', smul_assoc]⟩

instance : SMulCommClass (SoergelRing k n) (EnvelopingRing k n) M.carrier :=
  ⟨fun f e x ↦ by
    rw [smul_eq_tmul_one_smul, smul_eq_tmul_one_smul, ← mul_smul, mul_comm, mul_smul]⟩

variable {M N}

lemma map_smul_left (φ : M ⟶ N) (f : SoergelRing k n) (x : M.carrier) :
    φ.toLinearMap (f • x) = f • φ.toLinearMap x :=
  φ.toLinearMap.map_smul _ x

/-- Left multiplication by a polynomial of degree `e` raises degrees by `e`. -/
lemma smul_mem_grading {e : ℤ} {f : SoergelRing k n}
    (hf : f ∈ weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ)) e) {d : ℤ} {x : M.carrier}
    (hx : x ∈ M.grading d) : f • x ∈ M.grading (d + e) := by
  rw [← f.support_sum_monomial_coeff, Finset.sum_smul]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [← hf (mem_support_iff.1 hs)]
  generalize coeff s f = c
  clear hs
  induction s using Finsupp.induction generalizing c with
  | zero =>
    rw [monomial_zero', ← algebraMap_eq, algebraMap_smul, map_zero, add_zero]
    exact Submodule.smul_mem _ c hx
  | single_add l j s hl hj ih =>
    clear hl hj
    induction j with
    | zero => simpa using ih c
    | succ j ihj =>
      have hmul : monomial (Finsupp.single l (j + 1) + s) c =
          X l * monomial (Finsupp.single l j + s) c := by
        rw [X, monomial_mul, one_mul, Finsupp.single_add, add_comm (Finsupp.single l j), add_assoc]
      rw [hmul, mul_smul]
      have h := M.leftVar_smul_mem l ihj
      rw [show Finsupp.weight (fun _ ↦ (2 : ℤ)) (Finsupp.single l (j + 1) + s) =
          Finsupp.weight (fun _ ↦ (2 : ℤ)) (Finsupp.single l j + s) + 2 by
        rw [Finsupp.single_add, map_add, map_add, map_add, Finsupp.weight_single (r := 1), one_smul]
        ring, ← add_assoc]
      exact h

variable (M) (m : Fin (n - 1))

/-- The underlying module `R ⊗[Rˢ] M`, with `Rˢ` acting on `M` from the left. -/
abbrev SoergelTensorCarrier : Type u :=
  SoergelRing k n ⊗[↥(symmetricInvariants k n m)] M.carrier

/-- Right multiplication by `f` on `M`, linear over `Rˢ` acting from the left. -/
def rightMul : SoergelRing k n →ₗ[k]
    M.carrier →ₗ[↥(symmetricInvariants k n m)] M.carrier where
  toFun f :=
    { toFun := fun x ↦ ((1 : SoergelRing k n) ⊗ₜ[k] f) • x
      map_add' := smul_add _
      map_smul' := fun a x ↦ (smul_comm (a : SoergelRing k n) _ x).symm }
  map_add' f g := by
    ext x
    change ((1 : SoergelRing k n) ⊗ₜ[k] (f + g)) • x = _
    rw [TensorProduct.tmul_add, add_smul]; rfl
  map_smul' a f := by
    ext x
    change ((1 : SoergelRing k n) ⊗ₜ[k] (a • f)) • x = _
    rw [TensorProduct.tmul_smul, smul_assoc]; rfl

/-- The right action of `R` on `R ⊗[Rˢ] M`, through `M`. -/
def rightAction : SoergelRing k n →ₐ[k] Module.End k (M.SoergelTensorCarrier m) :=
  AlgHom.ofLinearMap
    { toFun := fun f ↦ ((M.rightMul m f).lTensor (SoergelRing k n)).restrictScalars k
      map_add' := fun f g ↦ by
        refine LinearMap.ext fun t ↦ ?_
        simp [LinearMap.lTensor_add]
      map_smul' := fun a f ↦ by
        refine LinearMap.ext fun t ↦ ?_
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul r x => simp [TensorProduct.tmul_smul]
        | add s t hs ht => simp only [map_add, hs, ht] }
    (by
      refine LinearMap.ext fun t ↦ ?_
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r x =>
        exact congrArg (r ⊗ₜ[↥(symmetricInvariants k n m)] ·)
          (one_smul (EnvelopingRing k n) x)
      | add s t hs ht => simp only [map_add, hs, ht])
    (fun f g ↦ by
      refine LinearMap.ext fun t ↦ ?_
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r x =>
        refine congrArg (r ⊗ₜ[↥(symmetricInvariants k n m)] ·) ?_
        change ((1 : SoergelRing k n) ⊗ₜ[k] (f * g)) • x =
          ((1 : SoergelRing k n) ⊗ₜ[k] f) • (((1 : SoergelRing k n) ⊗ₜ[k] g) • x)
        rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add s t hs ht => simp only [map_add, hs, ht])

/-- The action of `R ⊗[k] R` on `R ⊗[Rˢ] M`: the left factor multiplies `R`, the right factor
acts from the right on `M`. -/
def soergelTensorAction : EnvelopingRing k n →ₐ[k] Module.End k (M.SoergelTensorCarrier m) :=
  Algebra.TensorProduct.lift (Algebra.lsmul k k _) (M.rightAction m) fun f g ↦ by
    refine LinearMap.ext fun t ↦ ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul r x => rfl
    | add s t hs ht => simp only [map_add, hs, ht]

lemma soergelTensorAction_tmul (f g r : SoergelRing k n) (x : M.carrier) :
    M.soergelTensorAction m (f ⊗ₜ g) (r ⊗ₜ x) =
      (f * r) ⊗ₜ (((1 : SoergelRing k n) ⊗ₜ[k] g) • x) := rfl

/-- The degree `d` part of `R ⊗[Rˢ] M {-1}`. -/
def soergelTensorGrading (d : ℤ) : Submodule k (M.SoergelTensorCarrier m) :=
  Submodule.span k {t | ∃ (e d' : ℤ) (r : SoergelRing k n) (x : M.carrier),
    e + d' = d + 1 ∧ r ∈ weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ)) e ∧
      x ∈ M.grading d' ∧ r ⊗ₜ x = t}

lemma tmul_mem_soergelTensorGrading {e d' d : ℤ} {r : SoergelRing k n} {x : M.carrier}
    (h : e + d' = d + 1) (hr : r ∈ weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ)) e)
    (hx : x ∈ M.grading d') : r ⊗ₜ x ∈ M.soergelTensorGrading m d :=
  Submodule.subset_span ⟨e, d', r, x, h, hr, hx, rfl⟩

theorem isInternal_soergelTensorGrading :
    DirectSum.IsInternal (M.soergelTensorGrading m) := by
  have hne := left_ne_right m
  let S := symmetricInvariants k n m
  let v : SoergelRing k n := X (BraidGroup.left m)
  -- every element is uniquely `1 ⊗ a + x_m ⊗ b`
  let φ : (↥S × ↥S) →ₗ[↥S] SoergelRing k n :=
    LinearMap.coprod (LinearMap.toSpanSingleton _ _ 1) (LinearMap.toSpanSingleton _ _ v)
  have hφ : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨a, b⟩ h
      obtain ⟨ha, hb⟩ := Canon.Lemmas.LinkHomology.eq_zero_of_add_mul_X hne a.2 b.2
        (by simpa [φ, v, Subalgebra.smul_def] using h)
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · intro r
      induction r using MvPolynomial.induction_on' with
      | monomial s c =>
        obtain ⟨a, b, ha, hb, -, -, h⟩ := Canon.Lemmas.LinkHomology.exists_add_mul_X hne
          (isWeightedHomogeneous_monomial (fun _ ↦ (2 : ℤ)) s c rfl)
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), by simp [φ, v, h, Subalgebra.smul_def]⟩
      | add p q hp hq =>
        obtain ⟨a, rfl⟩ := hp
        obtain ⟨b, rfl⟩ := hq
        exact ⟨a + b, map_add _ _ _⟩
  let ψ : (M.carrier × M.carrier) ≃ₗ[↥S] M.SoergelTensorCarrier m :=
    ((TensorProduct.lid ↥S M.carrier).symm.prodCongr (TensorProduct.lid ↥S M.carrier).symm) ≪≫ₗ
      (TensorProduct.prodLeft ↥S ↥S ↥S ↥S M.carrier).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.ofBijective φ hφ) (LinearEquiv.refl _ _)
  have hψ : ∀ a b, ψ (a, b) = 1 ⊗ₜ a + v ⊗ₜ b := by
    intro a b
    change TensorProduct.congr (LinearEquiv.ofBijective φ hφ) (LinearEquiv.refl _ _)
      ((TensorProduct.prodLeft ↥S ↥S ↥S ↥S M.carrier).symm ((1 : ↥S) ⊗ₜ a, (1 : ↥S) ⊗ₜ b)) = _
    rw [(LinearEquiv.symm_apply_eq _).2 (show ((1 : ↥S) ⊗ₜ[↥S] a, (1 : ↥S) ⊗ₜ[↥S] b) =
      TensorProduct.prodLeft ↥S ↥S ↥S ↥S M.carrier
        (((1 : ↥S), (0 : ↥S)) ⊗ₜ a + ((0 : ↥S), (1 : ↥S)) ⊗ₜ b) by simp)]
    simp [φ]
    rfl
  let G : ℤ → Submodule k (M.carrier × M.carrier) := fun d ↦
    (M.grading (d + 1)).prod (M.grading (d - 1))
  have hG : DirectSum.IsInternal G := by
    have := ((M.shift (-1)).prod (M.shift 1)).isInternal
    simpa [G] using this
  have hmap : ∀ d, M.soergelTensorGrading m d =
      (G d).map (ψ.restrictScalars k).toLinearMap := by
    intro d
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨e, d', r, x, hed, hr, hx, rfl⟩
      obtain ⟨a, b, ha, hb, hae, hbe, rfl⟩ :=
        Canon.Lemmas.LinkHomology.exists_add_mul_X hne hr
      refine ⟨(a • x, b • x), ⟨?_, ?_⟩, ?_⟩
      · rw [SetLike.mem_coe, ← hed, add_comm]
        exact smul_mem_grading hae hx
      · rw [SetLike.mem_coe, show d - 1 = d' + (e - 2) by omega]
        exact smul_mem_grading hbe hx
      · change ψ (a • x, b • x) = _
        rw [hψ, TensorProduct.add_tmul]
        congr 1
        · change (1 : SoergelRing k n) ⊗ₜ[↥S] ((⟨a, ha⟩ : ↥S) • x) = _
          rw [← TensorProduct.smul_tmul, Subalgebra.smul_def, smul_eq_mul, mul_one]
        · change v ⊗ₜ[↥S] ((⟨b, hb⟩ : ↥S) • x) = _
          rw [← TensorProduct.smul_tmul, Subalgebra.smul_def, smul_eq_mul]
    · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      change ψ (a, b) ∈ _
      rw [hψ]
      refine Submodule.add_mem _ (M.tmul_mem_soergelTensorGrading m (e := 0) (zero_add _)
        (isWeightedHomogeneous_one k _) ha) ?_
      exact M.tmul_mem_soergelTensorGrading m (e := 2) (by ring)
        (isWeightedHomogeneous_X k _ _) hb
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hG ⊢
  rw [funext hmap]
  refine ⟨hG.1.map_orderIso (Submodule.orderIsoMapComap (ψ.restrictScalars k)), ?_⟩
  rw [← Submodule.map_iSup, hG.2, Submodule.map_top, LinearEquiv.range]

/-- `M ↦ B_m ⊗_R M`, realised as `R ⊗[Rˢ] M {-1}`: `R` acts on the left on the first factor and
on the right on `M`; the degree of `r ⊗ x` is `deg r + deg x - 1`.


-/
def soergelTensor : GradedBimodule k n :=
  letI : Module (EnvelopingRing k n) (M.SoergelTensorCarrier m) :=
    Module.compHom _ (M.soergelTensorAction m).toRingHom
  haveI : IsScalarTower k (EnvelopingRing k n) (M.SoergelTensorCarrier m) :=
    ⟨fun a e t ↦ by
      change M.soergelTensorAction m (a • e) t = a • M.soergelTensorAction m e t
      rw [map_smul]; rfl⟩
  { carrier := M.SoergelTensorCarrier m
    grading := M.soergelTensorGrading m
    isInternal := M.isInternal_soergelTensorGrading m
    leftVar_smul_mem := fun i d t ht ↦ by
      refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ :
        M.soergelTensorGrading m d ≤ (M.soergelTensorGrading m (d + 2)).comap
          (M.soergelTensorAction m (leftVar i))) ht)
      rintro _ ⟨e, d', r, x, hed, hr, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, leftVar, soergelTensorAction_tmul,
        ← Algebra.TensorProduct.one_def, one_smul]
      exact M.tmul_mem_soergelTensorGrading m (e := 2 + e) (by omega)
        ((isWeightedHomogeneous_X k _ i).mul hr) hx
    rightVar_smul_mem := fun i d t ht ↦ by
      refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ :
        M.soergelTensorGrading m d ≤ (M.soergelTensorGrading m (d + 2)).comap
          (M.soergelTensorAction m (rightVar i))) ht)
      rintro _ ⟨e, d', r, x, hed, hr, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, rightVar, soergelTensorAction_tmul, one_mul]
      exact M.tmul_mem_soergelTensorGrading m (e := e) (d' := d' + 2) (by omega) hr
        (M.rightVar_smul_mem i hx) }

lemma soergelTensor_smul (e : EnvelopingRing k n) (t : (M.soergelTensor m).carrier) :
    e • t = M.soergelTensorAction m e t := rfl

variable {M}

/-- `f` as a map linear over `Rˢ`, acting from the left. -/
def restrictInvariants (f : M ⟶ N) : M.carrier →ₗ[↥(symmetricInvariants k n m)] N.carrier where
  toFun := f.toLinearMap
  map_add' := map_add _
  map_smul' a x := map_smul_left f (a : SoergelRing k n) x

/-- The map `B_m ⊗_R f`. -/
def soergelTensorMap (f : M ⟶ N) : M.soergelTensor m ⟶ N.soergelTensor m where
  toLinearMap :=
    { toFun := (restrictInvariants m f).lTensor (SoergelRing k n)
      map_add' := map_add _
      map_smul' := fun e (t : M.SoergelTensorCarrier m) ↦ by
        change (restrictInvariants m f).lTensor _ (M.soergelTensorAction m e t) =
          N.soergelTensorAction m e ((restrictInvariants m f).lTensor _ t)
        induction e using TensorProduct.induction_on with
        | zero =>
          rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
          exact map_zero _
        | tmul a b =>
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul r x =>
            simp [soergelTensorAction_tmul, restrictInvariants]
          | add s t hs ht => simp only [map_add, hs, ht]
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb] }
  map_mem := by
    intro d t ht
    change (restrictInvariants m f).lTensor _ t ∈ N.soergelTensorGrading m d
    refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : M.soergelTensorGrading m d ≤
      (N.soergelTensorGrading m d).comap
        (((restrictInvariants m f).lTensor _).restrictScalars k)) ht)
    rintro _ ⟨e, d', r, x, hed, hr, hx, rfl⟩
    exact tmul_mem_soergelTensorGrading N m hed hr (f.map_mem hx)

variable (k n) in
/-- Tensoring over `R` with `B_m` from the left, as a functor. -/
def soergelTensorFunctor (m : Fin (n - 1)) : GradedBimodule k n ⥤ GradedBimodule k n where
  obj M := M.soergelTensor m
  map f := soergelTensorMap m f
  map_id M := by
    refine hom_ext (LinearMap.ext fun (t : M.SoergelTensorCarrier m) ↦ ?_)
    change (restrictInvariants m (𝟙 M)).lTensor _ t = t
    exact (LinearMap.lTensor_id_apply _ _ t)
  map_comp {M N L} f g := by
    refine hom_ext (LinearMap.ext fun (t : M.SoergelTensorCarrier m) ↦ ?_)
    change (restrictInvariants m (f ≫ g)).lTensor _ t =
      (restrictInvariants m g).lTensor _ ((restrictInvariants m f).lTensor _ t)
    rw [← LinearMap.lTensor_comp_apply]
    rfl

instance : (soergelTensorFunctor k n m).Additive where
  map_add {M N} {f g} := by
    refine hom_ext (LinearMap.ext fun (t : M.SoergelTensorCarrier m) ↦ ?_)
    change (restrictInvariants m (f + g)).lTensor _ t =
      (restrictInvariants m f).lTensor _ t + (restrictInvariants m g).lTensor _ t
    rw [show restrictInvariants m (f + g) = restrictInvariants m f + restrictInvariants m g from
      rfl, LinearMap.lTensor_add, LinearMap.add_apply]

end GradedBimodule

end Canon.LinkHomology

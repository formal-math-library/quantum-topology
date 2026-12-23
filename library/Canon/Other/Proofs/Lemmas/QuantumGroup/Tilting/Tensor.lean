import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Rigid
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorSpan
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylChain
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.RingTheory.Flat.Basic

/-!
# Tensor products of modules with Weyl filtrations in rank one

At every parameter the tensor product of two Weyl modules of quantum `sl₂` has a Weyl filtration,
by the vectors `v_a ⊗ F^(j) v_b`, and so has the tensor product of two modules with Weyl
filtrations.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} [Subsingleton I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k]
  {ζ : kˣ}

variable (D ζ) in
/-- The Weyl module of rank one as a finite-dimensional module. -/
def weylObject (i : I) (n : I → ℕ) : FinDimModule k (LusztigSpecialisation D ζ) :=
  haveI : Module.Finite k (WeylModule D ζ n) := finite_weylModule ζ i
  FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ n)

variable (D ζ) in
/-- The vector `F^(j) v` of the Weyl module. -/
def weylBasisVector (i : I) (n : I → ℕ) (j : ℕ) : weylObject D ζ i n :=
  (ofForm D ζ (lusztigForm.dividedF D i j) • weylVector D ζ n : WeylModule D ζ n)

lemma action_dividedE_weylBasisVector (i : I) (n : I → ℕ) (a j : ℕ) :
    (weylObject D ζ i n).action (ofForm D ζ (lusztigForm.dividedE D i a))
        (weylBasisVector D ζ i n j) =
      if a ≤ j then qChoose (ζ ^ D.d i) ((n i : ℤ) + a - j) a • weylBasisVector D ζ i n (j - a)
      else 0 :=
  dividedE_dividedF_smul (mem_weightSpace_nat weylVector_mem_weightSpace)
    (fun _ hr => dividedE_smul_weylVector i hr) a j

lemma weylBasisVector_mem_weightSpace (i : I) (n : I → ℕ) (j : ℕ) :
    weylBasisVector D ζ i n j ∈
      weightSpace D ζ (weylObject D ζ i n) fun _ : I => (n i : ℤ) - 2 * (j : ℕ) :=
  dividedF_smul_mem_weightSpace (M := WeylModule D ζ n) i
    (mem_weightSpace_nat weylVector_mem_weightSpace) j

lemma span_weylBasisVector (i : I) (n : I → ℕ) :
    Submodule.span k (Set.range fun j : Fin (n i + 1) => weylBasisVector D ζ i n j) = ⊤ :=
  span_dividedF_smul_weylVector i

lemma exists_eq_action_weylBasisVector (i : I) (n : I → ℕ) (u : weylObject D ζ i n) :
    ∃ a, u = (weylObject D ζ i n).action a (weylBasisVector D ζ i n 0) := by
  obtain ⟨a, ha⟩ := WeylModule.mk_surjective (D := D) (ζ := ζ) (n := n) u
  refine ⟨a, ha.symm.trans ((WeylModule.mk_eq_smul a).trans ?_)⟩
  show a • weylVector D ζ n = a • (ofForm D ζ (lusztigForm.dividedF D i 0) • weylVector D ζ n)
  rw [lusztigForm.dividedF_zero, map_one, one_smul]

lemma finrank_weylObject (i : I) (n : I → ℕ) : finrank k (weylObject D ζ i n) = n i + 1 :=
  finrank_weylModule ζ i

lemma sum_range_sub_two_mul {a b : ℕ} (h : b ≤ a) :
    ∑ j ∈ Finset.range (b + 1), (a + b - 2 * j + 1) = (a + 1) * (b + 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction b generalizing e with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ']
    have := ih e
    rw [Finset.sum_congr rfl (g := fun j => b + e + b - 2 * j + 1) fun j hj => by
      have := Finset.mem_range.1 hj; omega, this]
    simp only [Nat.mul_zero, Nat.sub_zero]
    ring

omit [Subsingleton I] in
lemma smul_mem_tensor {X Y : FinDimModule k (LusztigSpecialisation D ζ)}
    (S : Submodule (LusztigSpecialisation D ζ) (X ⊗ Y : FinDimModule k _)) (c : k)
    {t : X ⊗[k] Y} (ht : t ∈ S) : c • t ∈ S :=
  Submodule.smul_of_tower_mem (M := (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ))) S c ht

lemma hasWeylFiltration_tensor_weylObject (hD : D.IsFiniteType) (i : I)
    (n m : I → ℕ) :
    HasWeylFiltration D ζ (weylObject D ζ i n ⊗ weylObject D ζ i m :
      FinDimModule k (LusztigSpecialisation D ζ)) := by
  set X := weylObject D ζ i n with hX
  set Y := weylObject D ζ i m with hY
  let x : ℕ → X := weylBasisVector D ζ i n
  let y : ℕ → Y := weylBasisVector D ζ i m
  have hdim : finrank k (X ⊗ Y : FinDimModule k _) = (n i + 1) * (m i + 1) :=
    (finrank_tensorProduct (R := k) (S := k) (M := X) (M' := Y)).trans
      (by rw [finrank_weylObject, finrank_weylObject])
  have htop : ∀ (S : Submodule (LusztigSpecialisation D ζ) (X ⊗ Y : FinDimModule k _)),
      (∀ (u : X) (v : Y), (u ⊗ₜ[k] v : X ⊗[k] Y) ∈ S) → S = ⊤ := by
    refine fun S hS => Submodule.eq_top_iff'.2 fun t => ?_
    induction (t : X ⊗[k] Y) using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul u v => exact hS u v
    | add a b ha hb => exact S.add_mem ha hb
  rcases le_total (m i) (n i) with hnm | hnm
  · let z : ℕ → (X ⊗ Y : FinDimModule k _) := fun j => (x 0 ⊗ₜ[k] y j : X ⊗[k] Y)
    refine hasWeylFiltration_of_highest_chain i (m i + 1) z
      (fun j _ => n i + m i - 2 * j) (fun j hj => ?_) (fun j hj r hr => ?_) ?_ ?_
    · convert tmul_mem_weightSpace (X := X) (Y := Y) (weylBasisVector_mem_weightSpace i n 0)
        (weylBasisVector_mem_weightSpace i m j) using 2
      funext l
      simp only [Pi.add_apply]
      omega
    · show FinDimModule.tensorAction X Y _ (x 0 ⊗ₜ[k] y j) ∈ _
      rw [tensorAction_dividedE]
      refine Submodule.sum_mem _ fun l hl => ?_
      refine smul_mem_tensor _ _ ?_
      rcases eq_or_ne l 0 with rfl | h0
      · rw [lusztigForm.dividedE_zero, map_one, map_one, Module.End.one_apply, Nat.sub_zero,
          Nat.cast_zero, Finsupp.single_zero, lusztigForm.K_zero, one_mul,
          action_dividedE_weylBasisVector]
        split_ifs with hrj
        · rw [TensorProduct.tmul_smul]
          refine smul_mem_tensor _ _ ?_
          exact Submodule.subset_span ⟨j - r, by simp; omega, rfl⟩
        · rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      · rw [action_dividedE_weylBasisVector, if_neg (by omega), TensorProduct.zero_tmul]
        exact Submodule.zero_mem _
    · refine htop _ fun u v => ?_
      obtain ⟨a, rfl⟩ := exists_eq_action_weylBasisVector i n u
      refine FinDimModule.mem_of_left X Y _ (fun v => ?_) a v
      have hv : v ∈ Submodule.span k (Set.range fun l : Fin (m i + 1) => y l) :=
        (span_weylBasisVector i m).ge Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨l, rfl⟩ := hv
        exact Submodule.subset_span ⟨l, Set.mem_Iio.2 l.2, rfl⟩
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [TensorProduct.tmul_smul]; exact smul_mem_tensor _ c ha
    · rw [hdim, sum_range_sub_two_mul hnm]
  · let z : ℕ → (X ⊗ Y : FinDimModule k _) := fun j => (x j ⊗ₜ[k] y 0 : X ⊗[k] Y)
    refine hasWeylFiltration_of_highest_chain i (n i + 1) z
      (fun j _ => m i + n i - 2 * j) (fun j hj => ?_) (fun j hj r hr => ?_) ?_ ?_
    · convert tmul_mem_weightSpace (X := X) (Y := Y) (weylBasisVector_mem_weightSpace i n j)
        (weylBasisVector_mem_weightSpace i m 0) using 2
      funext l
      simp only [Pi.add_apply]
      omega
    · show FinDimModule.tensorAction X Y _ (x j ⊗ₜ[k] y 0) ∈ _
      rw [tensorAction_dividedE]
      refine Submodule.sum_mem _ fun l hl => ?_
      refine smul_mem_tensor _ _ ?_
      rcases eq_or_ne l r with rfl | hlr
      · rw [Nat.sub_self, lusztigForm.dividedE_zero, mul_one, action_dividedE_weylBasisVector]
        split_ifs with hrj
        · rw [← TensorProduct.smul_tmul']
          rw [show Y.action (ofForm D ζ (lusztigForm.K D (Finsupp.single i (l : ℤ)))) (y 0) =
            _ from K_single_smul_of_mem (weylBasisVector_mem_weightSpace i m 0) i l]
          rw [TensorProduct.tmul_smul]
          refine smul_mem_tensor _ _ (smul_mem_tensor _ _ ?_)
          exact Submodule.subset_span ⟨j - l, by simp; omega, rfl⟩
        · rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
      · rw [map_mul, map_mul, Module.End.mul_apply, action_dividedE_weylBasisVector (n := m),
          if_neg (by have := Finset.mem_range.1 hl; omega), map_zero, TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
    · refine htop _ fun u v => ?_
      obtain ⟨a, rfl⟩ := exists_eq_action_weylBasisVector i m v
      refine FinDimModule.mem_of_right X Y _
        (isPivotalElement_pivotalElement (ζ := ζ) hD).antipode_bijective (fun u => ?_) a u
      have hu : u ∈ Submodule.span k (Set.range fun l : Fin (n i + 1) => x l) :=
        (span_weylBasisVector i n).ge Submodule.mem_top
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨l, rfl⟩ := hu
        exact Submodule.subset_span ⟨l, Set.mem_Iio.2 l.2, rfl⟩
      | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        rw [← TensorProduct.smul_tmul']; exact smul_mem_tensor _ c ha
    · rw [hdim, sum_range_sub_two_mul hnm, mul_comm]

variable (D ζ) in
/-- A submodule of a finite-dimensional module as an object. -/
def subObject {X : FinDimModule k (LusztigSpecialisation D ζ)}
    (S : Submodule (LusztigSpecialisation D ζ) X) : FinDimModule k (LusztigSpecialisation D ζ) :=
  haveI : Module.Finite k S :=
    Module.Finite.of_injective (S.subtype.restrictScalars k) Subtype.val_injective
  FinDimModule.of k (LusztigSpecialisation D ζ) S

omit [Subsingleton I] in
/-- A property of finite-dimensional modules that holds for zero modules and for Weyl modules and
passes to extensions holds for every module with a Weyl filtration. -/
lemma induction_weylFiltration_of (hfin : ∀ n, Module.Finite k (WeylModule D ζ n))
    {P : FinDimModule k (LusztigSpecialisation D ζ) → Prop}
    (h0 : ∀ X : FinDimModule k (LusztigSpecialisation D ζ), Subsingleton X → P X)
    (hext : ∀ (A B C : FinDimModule k (LusztigSpecialisation D ζ))
      (f : A →ₗ[LusztigSpecialisation D ζ] B) (g : B →ₗ[LusztigSpecialisation D ζ] C),
      Function.Injective f → Function.Surjective g → Function.Exact f g → P A → P C → P B)
    (hw : ∀ n, haveI := hfin n; P (FinDimModule.of k (LusztigSpecialisation D ζ)
      (WeylModule D ζ n))) {X : FinDimModule k (LusztigSpecialisation D ζ)}
    (hX : HasWeylFiltration D ζ X) : P X := by
  obtain ⟨m, S, hS0, hS1, hS⟩ := hX
  have h00 : P (subObject D ζ (⊥ : Submodule (LusztigSpecialisation D ζ) X)) :=
    h0 _ (inferInstanceAs (Subsingleton ↥(⊥ : Submodule (LusztigSpecialisation D ζ) X)))
  have key : ∀ j : Fin (m + 1), P (subObject D ζ (S j)) := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hS0]; exact h00
    | succ j ih =>
      obtain ⟨hle, n, ⟨e⟩⟩ := hS j
      have := hfin n
      refine hext (subObject D ζ (S j.castSucc)) (subObject D ζ (S j.succ))
        (FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ n))
        (Submodule.inclusion hle) (e.toLinearMap ∘ₗ Submodule.mkQ _)
        (Submodule.inclusion_injective hle) (e.surjective.comp (Submodule.mkQ_surjective _))
        (fun y => ?_) ih (hw n)
      refine (LinearEquiv.map_eq_zero_iff e).trans ((Submodule.Quotient.mk_eq_zero _).trans ?_)
      exact ⟨fun h => ⟨⟨_, h⟩, Subtype.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
  have htop : P (subObject D ζ (⊤ : Submodule (LusztigSpecialisation D ζ) X)) :=
    hS1 ▸ key (Fin.last m)
  refine hext (subObject D ζ (⊥ : Submodule (LusztigSpecialisation D ζ) X)) X
    (subObject D ζ (⊤ : Submodule (LusztigSpecialisation D ζ) X))
    (Submodule.subtype _) Submodule.topEquiv.symm.toLinearMap Subtype.val_injective
    Submodule.topEquiv.symm.surjective (fun y => ?_) h00 htop
  show Submodule.topEquiv.symm y = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h => ⟨0, h.symm⟩, by rintro ⟨x, rfl⟩; exact (Submodule.mem_bot _).1 x.2⟩

/-- The same in rank one. -/
lemma induction_weylFiltration (i : I) {P : FinDimModule k (LusztigSpecialisation D ζ) → Prop}
    (h0 : ∀ X : FinDimModule k (LusztigSpecialisation D ζ), Subsingleton X → P X)
    (hext : ∀ (A B C : FinDimModule k (LusztigSpecialisation D ζ))
      (f : A →ₗ[LusztigSpecialisation D ζ] B) (g : B →ₗ[LusztigSpecialisation D ζ] C),
      Function.Injective f → Function.Surjective g → Function.Exact f g → P A → P C → P B)
    (hw : ∀ n, P (weylObject D ζ i n)) {X : FinDimModule k (LusztigSpecialisation D ζ)}
    (hX : HasWeylFiltration D ζ X) : P X :=
  induction_weylFiltration_of (fun _ => finite_weylModule ζ i) h0 hext hw hX

omit [Subsingleton I] in
/-- A linear map of modules tensored on the right with a module. -/
def rTensorMap {A B : FinDimModule k (LusztigSpecialisation D ζ)}
    (f : A →ₗ[LusztigSpecialisation D ζ] B) (Y : FinDimModule k (LusztigSpecialisation D ζ)) :
    (A ⊗ Y : FinDimModule k _) →ₗ[LusztigSpecialisation D ζ] (B ⊗ Y : FinDimModule k _) where
  toFun := LinearMap.rTensor Y (f.restrictScalars k)
  map_add' := map_add _
  map_smul' h t := by
    let F : A ⟶ B := ⟨FGModuleCat.ofHom (f.restrictScalars k),
      fun a => LinearMap.ext fun x => f.map_smul a x⟩
    exact FinDimModule.comm_apply (F ▷ Y) h t

omit [Subsingleton I] in
/-- A linear map of modules tensored on the left with a module. -/
def lTensorMap {A B : FinDimModule k (LusztigSpecialisation D ζ)}
    (X : FinDimModule k (LusztigSpecialisation D ζ)) (f : A →ₗ[LusztigSpecialisation D ζ] B) :
    (X ⊗ A : FinDimModule k _) →ₗ[LusztigSpecialisation D ζ] (X ⊗ B : FinDimModule k _) where
  toFun := LinearMap.lTensor X (f.restrictScalars k)
  map_add' := map_add _
  map_smul' h t := by
    let F : A ⟶ B := ⟨FGModuleCat.ofHom (f.restrictScalars k),
      fun a => LinearMap.ext fun x => f.map_smul a x⟩
    exact FinDimModule.comm_apply (X ◁ F) h t

omit [Subsingleton I] in
lemma hasWeylFiltration_of_subsingleton {X : FinDimModule k (LusztigSpecialisation D ζ)}
    (h : Subsingleton X) : HasWeylFiltration D ζ X :=
  ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun j => j.elim0⟩

/-- In rank one the tensor product of modules with Weyl filtrations has a Weyl filtration, at
every parameter. -/
theorem hasWeylFiltration_tensor (hD : D.IsFiniteType) (i : I)
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : HasWeylFiltration D ζ X)
    (hY : HasWeylFiltration D ζ Y) :
    HasWeylFiltration D ζ (X ⊗ Y : FinDimModule k _) := by
  refine induction_weylFiltration (P := fun A => HasWeylFiltration D ζ (A ⊗ Y : FinDimModule k _))
    i (fun A hA => hasWeylFiltration_of_subsingleton
      (inferInstanceAs (Subsingleton (A ⊗[k] Y))))
    (fun A B C f g hf hg hfg hA hC => HasWeylFiltration.of_exact (f := rTensorMap f Y)
      (g := rTensorMap g Y)
      (Module.Flat.rTensor_preserves_injective_linearMap (f.restrictScalars k) hf)
      (LinearMap.rTensor_surjective Y (g := g.restrictScalars k) hg)
      (rTensor_exact Y (f := f.restrictScalars k) (g := g.restrictScalars k) hfg hg) hA hC)
    (fun n => ?_) hX
  refine induction_weylFiltration
    (P := fun B => HasWeylFiltration D ζ (weylObject D ζ i n ⊗ B : FinDimModule k _))
    i (fun B hB => hasWeylFiltration_of_subsingleton
      (inferInstanceAs (Subsingleton (weylObject D ζ i n ⊗[k] B))))
    (fun A B C f g hf hg hfg hA hC => HasWeylFiltration.of_exact
      (f := lTensorMap (weylObject D ζ i n) f) (g := lTensorMap (weylObject D ζ i n) g)
      (Module.Flat.lTensor_preserves_injective_linearMap (f.restrictScalars k) hf)
      (LinearMap.lTensor_surjective _ (g := g.restrictScalars k) hg)
      (lTensor_exact _ (f := f.restrictScalars k) (g := g.restrictScalars k) hfg hg) hA hC)
    (fun m => hasWeylFiltration_tensor_weylObject hD i n m) hY

end Canon.LusztigSpecialisation

end

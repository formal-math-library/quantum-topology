import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Ribbon

/-!
# Submodules and quotients of weight modules

A subspace stable under the action is a weight module, as is the quotient by it. So the
epimorphisms of weight modules are the surjective morphisms.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}
  (p : Submodule ℂ X) (hp : ∀ u, ∀ x ∈ p, X.action u x ∈ p)

/-- A stable subspace with the restricted action. -/
def subModule : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r) where
  toFGModuleCat := FGModuleCat.of ℂ p
  action :=
    { toFun := fun u => (X.action u).restrict (hp u)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp)
      map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp)
      commutes' := fun c => LinearMap.ext fun x => Subtype.ext (by simp) }

/-- The quotient by a stable subspace. -/
def quotientModule : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r) where
  toFGModuleCat := FGModuleCat.of ℂ (X ⧸ p)
  action :=
    { toFun := fun u => p.mapQ p (X.action u) (hp u)
      map_one' := Submodule.linearMap_qext p (LinearMap.ext fun x => by simp)
      map_mul' := fun a b => Submodule.linearMap_qext p (LinearMap.ext fun x => by simp)
      map_zero' := Submodule.linearMap_qext p (LinearMap.ext fun x => by simp)
      map_add' := fun a b => Submodule.linearMap_qext p (LinearMap.ext fun x => by simp)
      commutes' := fun c => Submodule.linearMap_qext p (LinearMap.ext fun x => by simp) }

lemma isWeightModule_subModule (hX : isWeightModule r X) :
    isWeightModule r (subModule p hp) := by
  classical
  refine isWeightModule_of_span (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨⟨x, hx⟩, rfl⟩ : ∃ y : p, (y : subModule p hp) = x := ⟨x, rfl⟩
  set P : ℂ → Module.End ℂ X := fun μ => eigenMap (X.action H) fun ν => if ν = μ then 1 else 0
  have hQ : ∀ Q : Polynomial ℂ, Polynomial.aeval (X.action H) Q x ∈ p := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C a => simpa using p.smul_mem a hx
    | add a b ha hb => simpa using p.add_mem ha hb
    | monomial n a _ =>
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← map_pow,
        Module.End.mul_apply]
      exact p.smul_mem a (hp _ _ hx)
  have hP : ∀ μ, P μ x ∈ p := fun μ => hQ _
  have hw : ∀ μ (z : X), P μ z ∈ weightSpace X μ := fun μ z => by
    induction (hX.1 ▸ Submodule.mem_top : z ∈ ⨆ ν, weightSpace X ν) using
        Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mem ν y hy =>
      simp only [P, eigenMap_apply (mem_weightSpace.1 hy)]
      split_ifs with h
      · subst h; simpa using hy
      · simp
  have hsum : (⟨x, hx⟩ : p) =
      ∑ μ ∈ (Module.End.finite_hasEigenvalue (X.action H)).toFinset, (⟨P μ x, hP μ⟩ : p) := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum, ← LinearMap.sum_apply, sum_eigenMap_single hX.1,
      Module.End.one_apply]
  rw [show (⟨x, hx⟩ : subModule p hp) = _ from hsum]
  refine Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ ⟨?_, ?_⟩ <;>
    refine Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_)
  · exact mem_weightSpace.1 (hw μ x)
  · exact hX.2 μ _ (hw μ x)

lemma isWeightModule_quotientModule (hX : isWeightModule r X) :
    isWeightModule r (quotientModule p hp) := by
  refine isWeightModule_of_span (eq_top_iff.2 fun y hy => ?_)
  clear hy
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective p y
  induction (hX.1 ▸ Submodule.mem_top : x ∈ ⨆ ν, weightSpace X ν) using
      Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem μ v hv =>
    refine Submodule.mem_iSup_of_mem μ ⟨?_, ?_⟩ <;> refine Module.End.mem_eigenspace_iff.2 ?_
    · exact (congrArg p.mkQ (mem_weightSpace.1 hv)).trans (map_smul _ _ _)
    · exact (congrArg p.mkQ (hX.2 μ v hv)).trans (map_smul _ _ _)

end UnrolledQuantumGroup

namespace UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {X Y : UnrolledWeightModule r}

/-- The kernel of a morphism is stable. -/
lemma action_mem_ker (f : X ⟶ Y) (u : UnrolledQuantumGroup.Carrier r) (x : X.obj)
    (hx : x ∈ LinearMap.ker (linearMap f)) : X.obj.action u x ∈ LinearMap.ker (linearMap f) := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [linearMap_comm, hx, map_zero]

/-- The range of a morphism is stable. -/
lemma action_mem_range (f : X ⟶ Y) (u : UnrolledQuantumGroup.Carrier r) (y : Y.obj)
    (hy : y ∈ LinearMap.range (linearMap f)) :
    Y.obj.action u y ∈ LinearMap.range (linearMap f) := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨X.obj.action u x, linearMap_comm f u x⟩

lemma surjective_of_epi (f : X ⟶ Y) [Epi f] : Function.Surjective (linearMap f) := by
  set p := LinearMap.range (linearMap f)
  let Q : UnrolledWeightModule r :=
    ⟨quotientModule p (action_mem_range f), isWeightModule_quotientModule p _ Y.property⟩
  let π : Y ⟶ Q := ObjectProperty.homMk ⟨FGModuleCat.ofHom p.mkQ, fun _ => rfl⟩
  have h : f ≫ π = f ≫ (0 : Y ⟶ Q) := by
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_))
    refine LinearMap.ext fun x => ?_
    exact (Submodule.Quotient.mk_eq_zero p).2 ⟨x, rfl⟩
  have h0 := congrArg linearMap ((cancel_epi f).1 h)
  exact fun y => (Submodule.Quotient.mk_eq_zero p).1 (LinearMap.congr_fun h0 y)

lemma epi_of_surjective {f : X ⟶ Y} (h : Function.Surjective (linearMap f)) : Epi f :=
  ⟨fun _ _ e => ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := h y
      exact LinearMap.congr_fun (congrArg linearMap e) x)))⟩

end UnrolledWeightModule

end Canon

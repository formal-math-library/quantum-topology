/-
Tests for the extension of scalars of weight representations.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Published3.QuantumGroup.WeightRepBaseChange
import Canon.Published3.QuantumGroup.WeightRepTensor
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tests for `Canon.Published3.QuantumGroup.WeightRepBaseChange`

The elements `K_μ` act on `l ⊗ M` as on `M`; extension of scalars has the universal property of a
left adjoint of the restriction of scalars; and the vector representation of quantum `sl₂` over `k`
becomes the one over `l`.
-/

namespace Published3.QuantumGroup.WeightRepBaseChangeSanity

universe u

open CategoryTheory TensorProduct _root_.QuantumGroup WeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} (M : WeightRep D k q)
  (l : Type u) [CommRing l] [Algebra k l]

/-- The generators `E_i` act on the second factor. -/
theorem baseChange_E_tmul (i : I) (a : l) (v : M.V) :
    (M.baseChange l).E i (a ⊗ₜ[k] v) = a ⊗ₜ[k] M.E i v :=
  rfl

/-- The generators `F_i` act on the second factor. -/
theorem baseChange_F_tmul (i : I) (a : l) (v : M.V) :
    (M.baseChange l).F i (a ⊗ₜ[k] v) = a ⊗ₜ[k] M.F i v :=
  rfl

/-- The vector `a ⊗ v` has the weight of `v`. -/
theorem tmul_mem_weight {x : X} (a : l) {v : M.V} (hv : v ∈ M.weight x) :
    a ⊗ₜ[k] v ∈ (M.baseChange l).weight x :=
  Submodule.tmul_mem_baseChange_of_mem a hv

/-- The elements `K_μ` act on the second factor. -/
theorem baseChange_K (μ : X →+ ℤ) : (M.baseChange l).K μ = (M.K μ).baseChange l := by
  refine (M.baseChange l).linearMap_ext fun x v hv => ?_
  rw [(M.baseChange l).K_apply μ hv]
  refine baseChange_le (s := LinearMap.eqLocus
    (((Units.map (algebraMap k l : k →* l) q ^ μ x : lˣ) : l) • LinearMap.id)
    ((M.K μ).baseChange l)) (fun w hw => ?_) hv
  rw [LinearMap.mem_eqLocus, LinearMap.baseChange_tmul, M.K_apply μ hw, ← map_zpow,
    LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.tmul_smul, Units.coe_map,
    MonoidHom.coe_coe, algebraMap_smul]

/-- The functor sends the morphism `f` to the map `a ⊗ v ↦ a ⊗ f v`. -/
theorem extendScalars_map_tmul {M N : WeightRep D k q} (f : M ⟶ N) (a : l) (v : M.V) :
    ((extendScalars l).map f).1 (a ⊗ₜ[k] v) = a ⊗ₜ[k] f.1 v :=
  rfl

/-- Extension of scalars is left adjoint to restriction of scalars: a `k`-linear map from `M` to a
representation `N` over `l` that commutes with the `E_i` and the `F_i` and respects the weights is
the restriction of exactly one morphism from `l ⊗ M` to `N`. -/
theorem existsUnique_hom (N : WeightRep D l (Units.map (algebraMap k l : k →* l) q)) [Module k N.V]
    [IsScalarTower k l N.V] (f : M.V →ₗ[k] N.V) (hE : ∀ i v, f (M.E i v) = N.E i (f v))
    (hF : ∀ i v, f (M.F i v) = N.F i (f v)) (hw : ∀ x, ∀ v ∈ M.weight x, f v ∈ N.weight x) :
    ∃! g : M.baseChange l ⟶ N, ∀ v : M.V, g.1 ((1 : l) ⊗ₜ[k] v) = f v := by
  have hf (a : l) (v : M.V) : f.liftBaseChange l (a ⊗ₜ[k] v) = a • f v :=
    LinearMap.liftBaseChange_tmul _ _ _ _
  refine ⟨⟨f.liftBaseChange l, fun i => ?_, fun i => ?_, fun x v hv => ?_⟩, fun v => ?_,
    fun g hg => hom_ext ?_⟩
  · refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    change f.liftBaseChange l (a ⊗ₜ[k] M.E i v) = N.E i (f.liftBaseChange l (a ⊗ₜ[k] v))
    rw [hf, hf, hE, map_smul]
  · refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    change f.liftBaseChange l (a ⊗ₜ[k] M.F i v) = N.F i (f.liftBaseChange l (a ⊗ₜ[k] v))
    rw [hf, hf, hF, map_smul]
  · refine baseChange_le (s := (N.weight x).comap (f.liftBaseChange l)) (fun w h' => ?_) hv
    change f.liftBaseChange l ((1 : l) ⊗ₜ[k] w) ∈ N.weight x
    rw [hf, one_smul]
    exact hw x w h'
  · change f.liftBaseChange l ((1 : l) ⊗ₜ[k] v) = f v
    rw [hf, one_smul]
  · refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    let g' : l ⊗[k] M.V →ₗ[l] N.V := g.1
    have h₁ : g' ((1 : l) ⊗ₜ[k] v) = f v := hg v
    change g' (a ⊗ₜ[k] v) = f.liftBaseChange l (a ⊗ₜ[k] v)
    rw [hf, ← h₁, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end General

/-- The vector representation of quantum `sl₂` over `k` becomes the one over `l`. -/
theorem nonempty_iso_vectorRep {k : Type u} [CommRing k] (q : kˣ) (l : Type u) [CommRing l]
    [Algebra k l] : Nonempty ((vectorRep k q).baseChange l ≅
      vectorRep l (Units.map (algebraMap k l : k →* l) q)) := by
  let e : l ⊗[k] (Fin 2 → k) ≃ₗ[l] (Fin 2 → l) := TensorProduct.piScalarRight k l l (Fin 2)
  have he (a : l) (v : Fin 2 → k) : e (a ⊗ₜ[k] v) = fun j => v j • a :=
    TensorProduct.piScalarRightHom_tmul ..
  have hE (t : l ⊗[k] (Fin 2 → k)) :
      e ((Matrix.toLin' (!![0, 1; 0, 0] : Matrix _ _ k)).baseChange l t) = ![e t 1, 0] := by
    induction t with
    | zero =>
      rw [map_zero, map_zero]
      funext j
      fin_cases j <;> rfl
    | tmul a v =>
      rw [LinearMap.baseChange_tmul, he, he]
      funext j
      fin_cases j <;> simp [dotProduct]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]; simp
  have hF (t : l ⊗[k] (Fin 2 → k)) :
      e ((Matrix.toLin' (!![0, 0; 1, 0] : Matrix _ _ k)).baseChange l t) = ![0, e t 0] := by
    induction t with
    | zero =>
      rw [map_zero, map_zero]
      funext j
      fin_cases j <;> rfl
    | tmul a v =>
      rw [LinearMap.baseChange_tmul, he, he]
      funext j
      fin_cases j <;> simp [dotProduct]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]; simp
  have hsum (w : Fin 2 → l) :
      w 0 ⊗ₜ[k] (![1, 0] : Fin 2 → k) + w 1 ⊗ₜ[k] (![0, 1] : Fin 2 → k) = e.symm w := by
    refine e.injective ?_
    rw [map_add, he, he, e.apply_symm_apply]
    funext j
    fin_cases j <;> simp
  let q' : lˣ := Units.map (algebraMap k l : k →* l) q
  refine ⟨isoOfLinearEquiv (M := (vectorRep k q).baseChange l) (N := vectorRep l q') e
    (fun i => LinearMap.ext fun t => (hE t).trans (vectorRep_E l q' i (e t)).symm)
    (fun i => LinearMap.ext fun t => (hF t).trans (vectorRep_F l q' i (e t)).symm)
    (fun x t ht => ?_) fun x w hw => ?_⟩
  · refine baseChange_le (s := ((vectorRep l q').weight x).comap e.toLinearMap) (fun w h' => ?_) ht
    change e ((1 : l) ⊗ₜ[k] w) ∈ (vectorRep l q').weight x
    rw [he, mem_vectorRep_weight]
    have h'' := (mem_vectorRep_weight k q).1 h'
    exact ⟨fun hx => by rw [h''.1 hx, zero_smul], fun hx => by rw [h''.2 hx, zero_smul]⟩
  · have hw' := (mem_vectorRep_weight l q').1 hw
    refine (congrArg (· ∈ ((vectorRep k q).weight x).baseChange l) (hsum w)).mp (add_mem ?_ ?_)
    · rcases eq_or_ne 1 x with hx | hx
      · exact Submodule.tmul_mem_baseChange_of_mem _
          ((mem_vectorRep_weight k q).2 ⟨fun h => (h hx).elim, fun _ => rfl⟩)
      · rw [hw'.1 hx, TensorProduct.zero_tmul]
        exact zero_mem _
    · rcases eq_or_ne (-1) x with hx | hx
      · exact Submodule.tmul_mem_baseChange_of_mem _
          ((mem_vectorRep_weight k q).2 ⟨fun _ => rfl, fun h => (h hx).elim⟩)
      · rw [hw'.2 hx, TensorProduct.zero_tmul]
        exact zero_mem _

/-- Over the rational numbers too `E` sends the second basis vector of the vector representation to
the first. -/
theorem baseChange_vectorRep_E :
    ((vectorRep ℤ 1).baseChange ℚ).E () ((1 : ℚ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ)) =
      (1 : ℚ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ) :=
  congrArg ((1 : ℚ) ⊗ₜ[ℤ] ·) (vectorRep_E ℤ 1 () ![0, 1])

/-- The functor gives the same operator. -/
theorem extendScalars_vectorRep_E :
    ((extendScalars ℚ).obj (vectorRep ℤ 1)).E () ((1 : ℚ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ)) =
      (1 : ℚ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ) :=
  baseChange_vectorRep_E

end Published3.QuantumGroup.WeightRepBaseChangeSanity

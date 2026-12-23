import Canon.Topology.Knot.Khovanov.Lee

noncomputable section

open scoped TensorProduct

universe u

namespace Khovanov.Lee.Agreement

variable (R : Type u) [CommRing R]

/-- Over any commutative `R` with `2` a unit, the basis `basis R h` of `V` is `{a, b}` in this
order: `basis R h 0 = a` and `basis R h 1 = b` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-canonical-basis-a-v-v-b-v-v. -/
theorem basis_zero_one (h : IsUnit (2 : R)) : basis R h 0 = a R ∧ basis R h 1 = b R := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  refine ⟨?_, ?_⟩ <;>
  · simp only [basis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq]
    funext j
    fin_cases j <;> simp [ea, a, b, Matrix.toLinearEquiv', Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- Over any commutative `R`, `V ≅ A′` carries `m′ = m + m^Φ` to the product of `A′`
(module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-change-of-variables-a-b-and-the-perturbed-co-multiplication. -/
theorem equiv_mul (u w : DualNumber R) :
    equiv R (mul R (u ⊗ₜ w)) = equiv R u * equiv R w := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  ext <;> simp [ea, mul, mulPhi, LinearMap.mul'_apply, TrivSqZeroExt.algebraMap_eq_inl]

/-- Over any commutative `R`, Lee's table of `m′`: `m′(a ⊗ a) = 2a`, `m′(a ⊗ b) = 0`,
`m′(b ⊗ a) = 0`, `m′(b ⊗ b) = -2b` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-change-of-variables-a-b-and-the-perturbed-co-multiplication. -/
theorem mul_a_b :
    mul R (a R ⊗ₜ a R) = (2 : R) • a R ∧ mul R (a R ⊗ₜ b R) = 0 ∧
      mul R (b R ⊗ₜ a R) = 0 ∧ mul R (b R ⊗ₜ b R) = (-2 : R) • b R := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [mul, mulPhi, a, b, LinearMap.mul'_apply, TrivSqZeroExt.algebraMap_eq_inl] <;> ring

/-- Over any commutative `R`, Lee's table of `Δ′`: `Δ′(a) = a ⊗ a` and `Δ′(b) = b ⊗ b`
(module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-change-of-variables-a-b-and-the-perturbed-co-multiplication. -/
theorem comul_a_b : comul R (a R) = a R ⊗ₜ a R ∧ comul R (b R) = b R ⊗ₜ b R := by
  refine ⟨?_, ?_⟩ <;>
    simp [comul, Khovanov.comul, comulPhi, a, b, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub] <;> abel

/-- Over any commutative `R`, `Δ′(u) = Δ′(1) · (u ⊗ 1)` with `Δ′(1) = 1 ⊗ ω + ω ⊗ 1`: `Δ′`
transported by `V ≅ A′` is the map used by `Lee.comulAlong` (module
`Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-change-of-variables-a-b-and-the-perturbed-co-multiplication. -/
theorem equiv_comul (u : DualNumber R) :
    TensorProduct.map (equiv R).toLinearMap (equiv R).toLinearMap (comul R u) =
      ((1 : LeeAlgebra R) ⊗ₜ[R] QuadraticAlgebra.omega + QuadraticAlgebra.omega ⊗ₜ[R] 1) *
        (equiv R u ⊗ₜ[R] (1 : LeeAlgebra R)) := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  have e1 : equiv R 1 = 1 := by
    ext <;> simp [ea, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have eε : equiv R DualNumber.eps = QuadraticAlgebra.omega := by
    ext <;> simp [ea]
  have ωω : (QuadraticAlgebra.omega : LeeAlgebra R) * QuadraticAlgebra.omega = 1 := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  obtain ⟨r, s, rfl⟩ : ∃ r s : R, u = r • 1 + s • DualNumber.eps :=
    ⟨u.fst, u.snd, by ext <;> simp⟩
  simp only [map_add, map_smul, TensorProduct.add_tmul, mul_add, e1, eε]
  simp [comul, Khovanov.comul, comulPhi, e1, eε, Algebra.TensorProduct.tmul_mul_tmul, ωω,
    add_mul, TensorProduct.smul_tmul']

/-- Over any commutative `R`, Lee's merge along the two-to-one map `Fin 2 → Unit` is `m′`:
`u ⊗ w ↦ m′(u ⊗ w)` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-change-of-variables-a-b-and-the-perturbed-co-multiplication. -/
theorem mulAlong_pair (u w : DualNumber R) :
    mulAlong (R := R) (fun _ : Fin 2 => ()) (⨂ₜ[R] i, ![u, w] i) =
      ⨂ₜ[R] _ : Unit, mul R (u ⊗ₜ w) := by
  simp only [mulAlong, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
    PiTensorProduct.congr_tprod, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, AlgHom.toLinearMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← map_mul, ← equiv_mul, LinearEquiv.symm_apply_eq]
  simp [PiTensorProduct.singleAlgHom, PiTensorProduct.congr_tprod]
  exact congrArg (PiTensorProduct.tprod R) (funext fun _ => Pi.mulSingle_eq_same () _)

/-- Over any commutative `R`, on the merge along `Fin 2 → Unit` Lee's map minus Khovanov's is
`m^Φ`: `(Lee.mulAlong f - Khovanov.mulAlong R f)(u ⊗ w) = m^Φ(u ⊗ w)` (module
`Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem mulAlong_sub_pair (u w : DualNumber R) :
    (mulAlong (R := R) (fun _ : Fin 2 => ()) - Khovanov.mulAlong R (fun _ : Fin 2 => ()))
        (⨂ₜ[R] i, ![u, w] i) = ⨂ₜ[R] _ : Unit, mulPhi R (u ⊗ₜ w) := by
  have hK : Khovanov.mulAlong R (fun _ : Fin 2 => ()) (⨂ₜ[R] i, ![u, w] i) =
      ⨂ₜ[R] _ : Unit, u * w := by
    simp only [Khovanov.mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, AlgHom.toLinearMap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_mul]
    simp [PiTensorProduct.singleAlgHom]
    exact congrArg (PiTensorProduct.tprod R) (funext fun _ => Pi.mulSingle_eq_same () _)
  have hs : ∀ x : DualNumber R, (⨂ₜ[R] _ : Unit, x) =
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => DualNumber R) ()).symm x :=
    fun x => by simp
  rw [LinearMap.sub_apply, mulAlong_pair, hK, hs, hs, hs, ← map_sub]
  simp [mul, LinearMap.mul'_apply]

/-- Over any commutative `R`, Lee's split along `Fin 2 → Unit` with the section `() ↦ 0` is
`Δ′`, placed on the circles `0` and `1`: for the linear map `P` with `P(u ⊗ w) = u ⊗ w`,
`Lee.comulAlong f σ u = P(Δ′(u))` (module `Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-change-of-variables-a-b-and-the-perturbed-co-multiplication. -/
theorem comulAlong_split
    (P : DualNumber R ⊗[R] DualNumber R →ₗ[R] ⨂[R] _ : Fin 2, DualNumber R)
    (hP : ∀ u w, P (u ⊗ₜ w) = ⨂ₜ[R] i, ![u, w] i) (u : DualNumber R) :
    comulAlong (R := R) (fun _ : Fin 2 => ()) (fun _ => 0) (⨂ₜ[R] _ : Unit, u) =
      P (comul R u) := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  have es : ∀ z : LeeAlgebra R,
      (equiv R).symm z = TrivSqZeroExt.inl z.re + TrivSqZeroExt.inr z.im := fun _ => rfl
  have hs : (⨂ₜ[R] _ : Unit, u) =
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => DualNumber R) ()).symm u :=
    by simp
  have c1 : comulAlong (R := R) (fun _ : Fin 2 => ()) (fun _ => 0)
      (⨂ₜ[R] _ : Unit, (1 : DualNumber R)) =
        (⨂ₜ[R] i, ![1, DualNumber.eps] i) + ⨂ₜ[R] i, ![DualNumber.eps, 1] i := by
    simp only [comulAlong, mulAlong, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      PiTensorProduct.congr_tprod, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Finset.univ_unique, Finset.prod_singleton,
      AlgHom.toLinearMap_apply]
    simp [Finset.sum_filter, Fin.sum_univ_two, TensorProduct.lift.tmul,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.congr_symm_tprod]
    congr 1 <;> congr 1 <;> funext j <;> fin_cases j <;>
      ext <;> simp [ea, es, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have cε : comulAlong (R := R) (fun _ : Fin 2 => ()) (fun _ => 0)
      (⨂ₜ[R] _ : Unit, (DualNumber.eps : DualNumber R)) =
        (⨂ₜ[R] i, ![DualNumber.eps, DualNumber.eps] i) + ⨂ₜ[R] i, ![1, 1] i := by
    simp only [comulAlong, mulAlong, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      PiTensorProduct.congr_tprod, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Finset.univ_unique, Finset.prod_singleton,
      AlgHom.toLinearMap_apply]
    simp [Finset.sum_filter, Fin.sum_univ_two, TensorProduct.lift.tmul,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.congr_symm_tprod]
    congr 1 <;> congr 1 <;> funext j <;> fin_cases j <;>
      ext <;> simp [ea, es, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have p1 : comul R 1 = 1 ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 := by
    simp [comul, Khovanov.comul, comulPhi]
  have pε : comul R DualNumber.eps = DualNumber.eps ⊗ₜ DualNumber.eps + 1 ⊗ₜ 1 := by
    simp [comul, Khovanov.comul, comulPhi]
  obtain ⟨r, s, rfl⟩ : ∃ r s : R, u = r • 1 + s • DualNumber.eps :=
    ⟨u.fst, u.snd, by ext <;> simp⟩
  rw [hs]
  simp only [map_add, map_smul]
  simp only [PiTensorProduct.subsingletonEquiv_symm_apply']
  rw [c1, cε, p1, pε, map_add, map_add, hP, hP, hP, hP]

/-- Over any commutative `R`, on the split along `Fin 2 → Unit` with the section `() ↦ 0`, Lee's
map minus Khovanov's is `Δ^Φ`, placed on the circles `0` and `1`: for the linear map `P` with
`P(u ⊗ w) = u ⊗ w`, `(Lee.comulAlong f σ - Khovanov.comulAlong R f σ) u = P(Δ^Φ(u))` (module
`Canon.Topology.Knot.Khovanov.Lee`).
Catalogue: qt-def-lee-s-perturbation-on-the-khovanov-chain-complex. -/
theorem comulAlong_sub_split
    (P : DualNumber R ⊗[R] DualNumber R →ₗ[R] ⨂[R] _ : Fin 2, DualNumber R)
    (hP : ∀ u w, P (u ⊗ₜ w) = ⨂ₜ[R] i, ![u, w] i) (u : DualNumber R) :
    (comulAlong (R := R) (fun _ : Fin 2 => ()) (fun _ => 0) -
        Khovanov.comulAlong R (fun _ : Fin 2 => ()) (fun _ => 0)) (⨂ₜ[R] _ : Unit, u) =
      P (comulPhi R u) := by
  have hs : (⨂ₜ[R] _ : Unit, u) =
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => DualNumber R) ()).symm u :=
    by simp
  have k1 : Khovanov.comulAlong R (fun _ : Fin 2 => ()) (fun _ => 0)
      (⨂ₜ[R] _ : Unit, (1 : DualNumber R)) =
        (⨂ₜ[R] i, ![1, DualNumber.eps] i) + ⨂ₜ[R] i, ![DualNumber.eps, 1] i := by
    simp only [Khovanov.comulAlong, Khovanov.mulAlong, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Finset.univ_unique, Finset.prod_singleton,
      AlgHom.toLinearMap_apply]
    simp [Finset.sum_filter, Fin.sum_univ_two, TensorProduct.lift.tmul, Khovanov.comul,
      PiTensorProduct.singleAlgHom_apply]
    congr 1 <;> congr 1 <;> funext j <;> fin_cases j <;> simp
  have kε : Khovanov.comulAlong R (fun _ : Fin 2 => ()) (fun _ => 0)
      (⨂ₜ[R] _ : Unit, (DualNumber.eps : DualNumber R)) =
        ⨂ₜ[R] i, ![DualNumber.eps, DualNumber.eps] i := by
    simp only [Khovanov.comulAlong, Khovanov.mulAlong, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Finset.univ_unique, Finset.prod_singleton,
      AlgHom.toLinearMap_apply]
    simp [Finset.sum_filter, Fin.sum_univ_two, TensorProduct.lift.tmul, Khovanov.comul,
      PiTensorProduct.singleAlgHom_apply]
    have h0 : PiTensorProduct.tprod R
        ((Pi.mulSingle 0 DualNumber.eps : Fin 2 → DualNumber R) *
          (Pi.mulSingle 0 DualNumber.eps : Fin 2 → DualNumber R)) = 0 :=
      MultilinearMap.map_coord_zero _ (0 : Fin 2) (by simp)
    rw [h0, add_zero]
    congr 1
    funext j
    fin_cases j <;> simp
  have key : Khovanov.comulAlong R (fun _ : Fin 2 => ()) (fun _ => 0) (⨂ₜ[R] _ : Unit, u) =
      P (Khovanov.comul R u) := by
    have p1 : Khovanov.comul R 1 = 1 ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 := by
      simp [Khovanov.comul]
    have pε : Khovanov.comul R DualNumber.eps = DualNumber.eps ⊗ₜ DualNumber.eps := by
      simp [Khovanov.comul]
    obtain ⟨r, s, rfl⟩ : ∃ r s : R, u = r • 1 + s • DualNumber.eps :=
      ⟨u.fst, u.snd, by ext <;> simp⟩
    rw [hs]
    simp only [map_add, map_smul]
    simp only [PiTensorProduct.subsingletonEquiv_symm_apply']
    rw [k1, kε, p1, pε, map_add, hP, hP, hP]
  rw [LinearMap.sub_apply, comulAlong_split R P hP, key, ← map_sub]
  simp [comul]

section Cube

variable {R} {X : Type u} [Fintype X] [DecidableEq X] {res : (X → Bool) → Set (ℝ × ℝ)}
  [∀ J, Fintype (ConnectedComponents (res J))] {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
  {C : CubeComplex R res edge}

end Cube

end Khovanov.Lee.Agreement

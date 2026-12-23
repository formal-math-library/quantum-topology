/-
Automorphisms of a quantum group and the twists of its representations by them.
-/
import Canon.QuantumGroup.SymmetricPair
import Canon.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.HopfAutomorphism.TwistFinite

/-!
# Automorphisms of the quantum group and twisted representations

An automorphism `σ` of the Dynkin diagram that preserves the symmetrizers permutes the generators
of `U_q(𝔤)`, and a representation can be twisted by any automorphism of the Hopf algebra.

## Main definitions

* `QuantumGroup.Uq.diagramHom`: the map of `U_q(𝔤)` given by a diagram automorphism.
* `QuantumGroup.Uq.diagramEquiv`: the same, as an automorphism of the bialgebra.
* `QuantumGroup.OIntRep.twist`: the twist of an object of `O_int`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

variable {I : Type*} {C : CartanDatum I}

namespace CartanDatum.IsDiagramAutomorphism

variable {σ : Equiv.Perm I} (hσ : C.IsDiagramAutomorphism σ) (hd : ∀ i, C.d (σ i) = C.d i)

include hσ hd in
/-- A diagram automorphism that preserves the symmetrizers preserves the pairings with the simple
roots. -/
theorem pairing_mapDomain (μ : I →₀ ℤ) (i : I) :
    (RootDatum.rootLattice C).pairing (σ i) (μ.mapDomain σ) =
      (RootDatum.rootLattice C).pairing i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single j n =>
    simp [RootDatum.rootLattice, Finsupp.mapDomain_single, hσ.cartan_apply, hd]

include hσ in
/-- The inverse of a diagram automorphism is one. -/
theorem symm : C.IsDiagramAutomorphism σ.symm :=
  ⟨fun i j => by simpa using (hσ.cartan_apply (σ.symm i) (σ.symm j)).symm⟩

omit hσ in
include hd in
/-- The inverse of a permutation that preserves the symmetrizers preserves them. -/
theorem d_symm_apply (i : I) : C.d (σ.symm i) = C.d i := by
  simpa using (hd (σ.symm i)).symm

end CartanDatum.IsDiagramAutomorphism

namespace Uq

variable (k : Type*) [Field k] (q : kˣ)

/-- The map of the quantum group of the root lattice given by an automorphism `σ` of the Dynkin
diagram, as an algebra map: `E_i ↦ E_(σ i)`, `F_i ↦ F_(σ i)`, `K_μ ↦ K_(σ μ)`.

See more: balagovic-kolb-universal-k-matrix p.48
See more: balagovic-kolb-universal-k-matrix p.25
Convention: `σ` has also to preserve the symmetrizers, without which these values do not respect the relations; for a connected diagram this is automatic. -/
noncomputable def diagramHom (σ : Equiv.Perm I) (hσ : C.IsDiagramAutomorphism σ)
    (hd : ∀ i, C.d (σ i) = C.d i) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  Uq.lift (fun i => Uq.E k q _ (σ i)) (fun i => Uq.F k q _ (σ i))
    (fun μ => Uq.K k q _ (μ.mapDomain σ))
    (by rw [Finsupp.mapDomain_zero, Uq.K_zero])
    (fun μ ν => by rw [Uq.K_mul_K, Finsupp.mapDomain_add])
    (fun μ i => by rw [Uq.K_mul_E, hσ.pairing_mapDomain hd])
    (fun μ i => by rw [Uq.K_mul_F, hσ.pairing_mapDomain hd])
    (fun i => by
      rw [Uq.E_mul_F_sub, hd]
      simp [RootDatum.rootLattice, Finsupp.mapDomain_single, ← Finsupp.single_neg])
    (fun i j hij => Uq.E_mul_F_comm (σ.injective.ne hij))
    (fun i j hij => by
      have h := Uq.qSerre_E (k := k) (q := q) (R := RootDatum.rootLattice C) (σ.injective.ne hij)
      simpa [CartanDatum.serreExp, hσ.cartan_apply, hd] using h)
    (fun i j hij => by
      have h := Uq.qSerre_F (k := k) (q := q) (R := RootDatum.rootLattice C) (σ.injective.ne hij)
      simpa [CartanDatum.serreExp, hσ.cartan_apply, hd] using h)

variable {k q}

/-- `φ E_i = E_(σ i)`. -/
@[simp]
theorem diagramHom_E {σ : Equiv.Perm I} (hσ : C.IsDiagramAutomorphism σ)
    (hd : ∀ i, C.d (σ i) = C.d i) (i : I) :
    diagramHom k q σ hσ hd (E k q (RootDatum.rootLattice C) i) = E k q _ (σ i) :=
  lift_E ..

/-- `φ F_i = F_(σ i)`. -/
@[simp]
theorem diagramHom_F {σ : Equiv.Perm I} (hσ : C.IsDiagramAutomorphism σ)
    (hd : ∀ i, C.d (σ i) = C.d i) (i : I) :
    diagramHom k q σ hσ hd (F k q (RootDatum.rootLattice C) i) = F k q _ (σ i) :=
  lift_F ..

/-- `φ K_μ = K_(σ μ)`, where `σ` permutes the simple roots. -/
@[simp]
theorem diagramHom_K {σ : Equiv.Perm I} (hσ : C.IsDiagramAutomorphism σ)
    (hd : ∀ i, C.d (σ i) = C.d i) (μ : I →₀ ℤ) :
    diagramHom k q σ hσ hd (K k q (RootDatum.rootLattice C) μ) = K k q _ (μ.mapDomain σ) :=
  lift_K ..

/-- The maps of mutually inverse permutations are inverse to each other. -/
theorem diagramHom_comp_eq_id {σ σ' : Equiv.Perm I} (hσ : C.IsDiagramAutomorphism σ)
    (hd : ∀ i, C.d (σ i) = C.d i) (hσ' : C.IsDiagramAutomorphism σ')
    (hd' : ∀ i, C.d (σ' i) = C.d i) (h : ∀ i, σ' (σ i) = i) :
    (diagramHom k q σ' hσ' hd').comp (diagramHom k q σ hσ hd) = AlgHom.id k _ := by
  refine hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
  · rw [AlgHom.comp_apply, diagramHom_E, diagramHom_E, h]; rfl
  · rw [AlgHom.comp_apply, diagramHom_F, diagramHom_F, h]; rfl
  · rw [AlgHom.comp_apply, diagramHom_K, diagramHom_K, ← Finsupp.mapDomain_comp,
      show ⇑σ' ∘ ⇑σ = id from funext h, Finsupp.mapDomain_id]
    rfl

variable (k q) in
/-- The automorphism of the bialgebra `U_q(𝔤)` given by a diagram automorphism `σ`: the map
`diagramHom`, whose inverse is that of `σ⁻¹`.

See more: balagovic-kolb-universal-k-matrix p.48
See more: balagovic-kolb-universal-k-matrix p.25
Convention: `σ` has also to preserve the symmetrizers, as for `diagramHom`; an automorphism of the Hopf algebra is one of the bialgebra. -/
noncomputable def diagramEquiv (σ : Equiv.Perm I) (hσ : C.IsDiagramAutomorphism σ)
    (hd : ∀ i, C.d (σ i) = C.d i) :
    Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C) :=
  have hroot : ∀ j, (RootDatum.rootLattice C).root j = Finsupp.single j 1 := fun _ => rfl
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom (diagramHom k q σ hσ hd)
      (diagramHom k q σ.symm hσ.symm (CartanDatum.IsDiagramAutomorphism.d_symm_apply hd))
      (diagramHom_comp_eq_id _ _ hσ hd σ.apply_symm_apply)
      (diagramHom_comp_eq_id hσ hd _ _ σ.symm_apply_apply))
    (hom_ext
      (fun i => by simp [counit_apply])
      (fun i => by simp [counit_apply])
      (fun μ => by simp [counit_apply]))
    (hom_ext
      (fun i => by simp [comul_apply, hroot])
      (fun i => by simp [comul_apply, hroot, ← Finsupp.single_neg])
      (fun μ => by simp [comul_apply]))

/-- An automorphism of the bialgebra commutes also with the opposite comultiplication. -/
theorem comulOp_comp_of_comul
    (φ : Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C)) :
    (comulOp k q (RootDatum.rootLattice C)).comp
        (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) =
      (Algebra.TensorProduct.map
        (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
        (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))).comp
          (comulOp k q (RootDatum.rootLattice C)) := by
  set f : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C) := ↑φ
  refine AlgHom.ext fun v => ?_
  have hflip : ∀ w, comulOp k q (RootDatum.rootLattice C) w =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) w) :=
    DFunLike.congr_fun (comulOp_eq (k := k) (q := q) (R := RootDatum.rootLattice C))
  have hc : Coalgebra.comul (R := k) (f v) =
      TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) v) :=
    (LinearMap.congr_fun (CoalgHomClass.map_comp_comul φ) v).symm
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hflip, hflip, hc]
  induction Coalgebra.comul (R := k) v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rfl

end Uq

variable [Fintype I] [DecidableEq I] {k : Type u} [Field k] {q : kˣ} [Fact C.IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- The twist `M^φ` of an object of `O_int` by an automorphism `φ` of the Hopf algebra `U_q(𝔤)`:
the same space, on which `u` acts as `φ u`.  It is again an object of `O_int`.

See more: balagovic-kolb-universal-k-matrix p.22
See more: balagovic-kolb-universal-k-matrix p.21
Convention: an automorphism of the Hopf algebra is an automorphism of the bialgebra, which then commutes with the antipode; the opposite comultiplication has the same automorphisms. -/
noncomputable def OIntRep.twist (M : OIntRep C q)
    (φ : Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C)) :
    OIntRep C q where
  V := M.V
  ρ := M.ρ.comp (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
  iSup_weightSpace :=
    Uq.iSup_weightSpace_comp_eq_top (Fact.out : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) M.ρ M.iSup_weightSpace
      (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
      (EquivLike.injective φ) (Uq.comulOp_comp_of_comul φ)
  finiteDimensional := M.finiteDimensional

end QuantumGroup

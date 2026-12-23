/-
Tests for the equivalence between equivariant modules and quasi-coherent sheaves.
-/
import Canon.Lemmas.Published5.SheafIso
import Canon.Published5.EquivariantEquivalence
import Canon.Published5.EquivariantModule.Sanity
import Canon.Published5.EquivariantSheaf.Sanity
import Canon.Published5.SheafModule.Sanity

/-!
# Tests for the equivalence between equivariant modules and quasi-coherent sheaves

* the functors of the equivalence are the sheaf of an equivariant module and the equivariant module
  of a sheaf (`functor_equivalenceQCoh`, `inverse_equivalenceQCoh`), and its unit is the inverse of
  the evaluation at the unit section (`unitIso_inv_app`);
* a section over the universal point that is constant along the torsor goes to its value
  (`unitIso_inv_app_of_eq_one_tmul`);
* an element of an equivariant module that is invariant under the group scheme is the value of a
  unique section of its sheaf over the whole quotient stack (`existsUnique_structureSheaf_hom`);
* the quasi-coherent sheaves on the quotient stack are the modules over the algebra of functions on
  the representation variety, for Mathlib's notion of a module in the monoidal category of
  representations (`nonempty_mod_equivalence`);
* for the free group on two generators, the fundamental group of a surface with a puncture, the
  quotient stack is `[G × G / G]`, and the structure sheaf corresponds to `H ⊗ H` with the diagonal
  conjugation (`exists_linearEquiv_freeGroup`);
* for the group with one element, the quasi-coherent sheaves on the quotient stack are the
  representations of the group scheme (`nonempty_comod_equivalence`).
-/

namespace Published5.EquivariantModule

noncomputable section

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

/-- The equivalence sends an equivariant module to its sheaf. -/
theorem functor_equivalenceQCoh :
    (equivalenceQCoh (k := k) (H := H) (Γ := Γ)).functor = toSheaf :=
  rfl

/-- The inverse of the equivalence sends a sheaf to its equivariant module. -/
theorem inverse_equivalenceQCoh :
    (equivalenceQCoh (k := k) (H := H) (Γ := Γ)).inverse = ofSheaf :=
  rfl

/-- The inverse of the unit of the equivalence is the evaluation at the unit section. -/
theorem unitIso_inv_app (M : EquivariantModule k H Γ) :
    equivalenceQCoh.unitIso.inv.app M = counit.app M :=
  let i : toSheaf ⋙ ofSheaf ≅ 𝟭 (EquivariantModule k H Γ) := asIso counit
  unitIso_changeInverse toSheaf.asEquivalence ofSheaf i M

/-- A section of the sheaf of an equivariant module over the universal point that is constant along
the torsor goes to its value. -/
theorem unitIso_inv_app_of_eq_one_tmul (M : EquivariantModule k H Γ) (m : M.rep.carrier)
    (n : Fiber (toSheaf.obj M) (universalPoint k H Γ))
    (hn : Pullback.ofFiber M (universalPoint k H Γ) n =
      (1 : (universalPoint k H Γ).torsor.carrier) ⊗ₜ m) :
    (equivalenceQCoh.unitIso.inv.app M).1 n = m := by
  rw [unitIso_inv_app]
  refine (congrArg (unitEval M) hn).trans ((unitEval_tmul M _ m).trans ?_)
  rw [map_one, one_smul]

/-- The function one, as a section over the whole quotient stack of the sheaf of the functions on
the representation variety. -/
def structureSheafHom : BasedCategory.QCoh.structureSheaf (HomQuotientStack k H Γ) ⟶
    toSheaf.obj (regular k H Γ) :=
  ⟨fun y => LinearMap.toSpanSingleton _ _ (regularOne y.2), fun {x _} φ r =>
    ((restrict (regular k H Γ) φ.2).map_smulₛₗ r (regularOne x.2)).trans
      (congrArg (φ.1.1.hom r • ·) (restrict_regularOne φ.2)) |>.symm⟩

/-- A map of equivariant modules out of the functions, as a section of a sheaf. -/
theorem unitIso_inv_app_structureSheafHom {M : EquivariantModule k H Γ} (g : regular k H Γ ⟶ M) :
    (equivalenceQCoh.unitIso.inv.app M).1 (Fiber.app (structureSheafHom ≫ toSheaf.map g)
        (universalPoint k H Γ) (1 : HomCoordinateRing k H Γ)) =
      g.1 (1 : HomCoordinateRing k H Γ) := by
  rw [unitIso_inv_app]
  refine (counitApp_map g _).trans (congrArg g.1 ?_)
  have h := unitIso_inv_app_of_eq_one_tmul (regular k H Γ) (1 : HomCoordinateRing k H Γ)
    (regularOne (universalPoint k H Γ)) rfl
  rw [unitIso_inv_app] at h
  exact (congrArg (counitApp (regular k H Γ))
    (one_smul (HomCoordinateRing k H Γ) (regularOne (universalPoint k H Γ)))).trans h

/-- An invariant element of an equivariant module is the value at the unit section of a unique
section of its sheaf over the whole quotient stack. -/
theorem existsUnique_structureSheaf_hom (M : EquivariantModule k H Γ) (m : M.rep.carrier)
    (hm : M.rep.coact m = m ⊗ₜ[k] (1 : H)) :
    ∃! α : BasedCategory.QCoh.structureSheaf (HomQuotientStack k H Γ) ⟶ toSheaf.obj M,
      (equivalenceQCoh.unitIso.inv.app M).1
        (Fiber.app α (universalPoint k H Γ) (1 : HomCoordinateRing k H Γ)) = m := by
  have : IsIso (structureSheafHom (k := k) (H := H) (Γ := Γ)) :=
    isIso_of_bijective_app _ fun y => bijective_smul_regularOne y.2
  let l : HomCoordinateRing k H Γ →ₗ[HomCoordinateRing k H Γ] M.rep.carrier :=
    LinearMap.toSpanSingleton _ _ m
  have hl : ∀ x, tensorSMul x (m ⊗ₜ[k] (1 : H)) = (l.restrictScalars k).rTensor H x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a h => simp [l]
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy]
  let g : regular k H Γ ⟶ M := ⟨l, fun a =>
    ((M.coact_smul a m).trans (congrArg _ hm)).trans (hl (conjugation k H Γ a))⟩
  refine ⟨structureSheafHom ≫ toSheaf.map g,
    (unitIso_inv_app_structureSheafHom g).trans (one_smul _ m), fun α hα => ?_⟩
  obtain ⟨g', hg'⟩ := toSheaf.map_surjective (inv structureSheafHom ≫ α)
  obtain rfl : structureSheafHom ≫ toSheaf.map g' = α := by rw [hg', IsIso.hom_inv_id_assoc]
  have h := (unitIso_inv_app_structureSheafHom g').symm.trans hα
  exact congrArg (structureSheafHom ≫ toSheaf.map ·)
    (Subtype.ext (LinearMap.ext_ring (h.trans (one_smul _ m).symm)))

variable (k H Γ) in
/-- The quasi-coherent sheaves on the quotient stack are the modules, in the category of
representations of the group scheme, over the algebra of functions on the representation variety. -/
theorem nonempty_mod_equivalence :
    Nonempty ((HomQuotientStack k H Γ).QCoh ≌ Mod (Comod.{u, u, u} k H) (functions k H Γ)) :=
  have := isEquivalence_toMod (k := k) (H := H) (Γ := Γ)
  ⟨equivalenceQCoh.symm.trans (toMod k H Γ).asEquivalence⟩

variable (k H) in
/-- For the free group on two generators, the fundamental group of the torus without a disk, the
equivalence sends the structure sheaf of the quotient stack `[G × G / G]` to the functions on
`G × G`, with the diagonal conjugation. -/
theorem exists_linearEquiv_freeGroup :
    ∃ e : H ⊗[k] H ≃ₗ[k] (equivalenceQCoh.inverse.obj (BasedCategory.QCoh.structureSheaf
        (HomQuotientStack k H (FreeGroup (ULift.{u} Bool))))).rep.carrier,
      ∀ f, (equivalenceQCoh.inverse.obj (BasedCategory.QCoh.structureSheaf
        (HomQuotientStack k H (FreeGroup (ULift.{u} Bool))))).rep.coact (e f) =
          e.toLinearMap.rTensor H (pairConjugation k H f) := by
  obtain ⟨i⟩ := nonempty_ofSheaf_structureSheaf_iso k H (FreeGroup (ULift.{u} Bool))
  let φ := HomCoordinateRing.freeGroupMap k H
  have hi : Function.Bijective i.inv.1 := Function.bijective_iff_has_inverse.2 ⟨i.hom.1,
    fun a => congrArg (fun g => g.1 a) i.inv_hom_id,
    fun a => congrArg (fun g => g.1 a) i.hom_inv_id⟩
  refine ⟨LinearEquiv.ofBijective ((i.inv.1.restrictScalars k).comp φ.toLinearMap)
    (hi.comp HomCoordinateRing.bijective_freeGroup), fun f => ?_⟩
  exact (i.inv.2 (φ f)).trans ((congrArg ((i.inv.1.restrictScalars k).rTensor H)
    (map_pairConjugation f).symm).trans (LinearMap.rTensor_comp_apply H (i.inv.1.restrictScalars k)
      φ.toLinearMap (pairConjugation k H f)).symm)

/-- For the group with one element, the quasi-coherent sheaves on the quotient stack are the
representations of the group scheme. -/
theorem nonempty_comod_equivalence [Subsingleton Γ] :
    Nonempty (Comod.{u, u, u} k H ≌ (HomQuotientStack k H Γ).QCoh) :=
  have := isEquivalence_forget k H Γ
  ⟨(forget k H Γ).asEquivalence.symm.trans equivalenceQCoh⟩

end

end Published5.EquivariantModule

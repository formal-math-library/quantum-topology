/-
Indecomposable module categories over Vec_G^ω come from twisted group algebras: the proof.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.GroupAlgebraSemisimple
import Canon.Lemmas.TensorCat.GroupTheoretical.RightGenerator
import Canon.Lemmas.TensorCat.GroupTheoretical.RightInternalHom
import Canon.Lemmas.TensorCat.GroupTheoretical.StabilizerAlgebra
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.TensorCat.GroupTheoretical.Statements

/-!
# Indecomposable module categories over `Vec_G^ω` are of the form `M(H, ψ)`
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction groupCohomology
  VecG RightAction

universe w v₂ u₂

/-- Every indecomposable finite semisimple right module category over `Vec_G^ω` is equivalent,
as a module category, to some `M(H, ψ)`.

Route: Example 9.7.2 of the book sketches a proof: the simple objects of `M` form a homogeneous
space `G/L`, and the associativity constraint of `M` gives the cochain. The second step is
`RightAction.exists_cochain_stabilizer`, for the stabiliser `H` of one simple object `m`.
Departure: neither the set of simple objects nor the classification for `ω = 1` (Example 7.4.10),
which the sketch generalises, is used; `M` is compared with the modules over the internal End of
`m`, as in Ostrik's theorem. `m` generates
(`RightAction.exists_retract_action_of_indecomposable`);
internal Homs out of `m` exist (`VecG.nonempty_evaluations`); the internal End of `m` is
`A(H, ψ)` (`RightAction.exists_universal_action`); every module
over it is free (`RightAction.IsTwistedGroupAlgebra.nonempty_iso_free_core`), so `n ↦ Hom(m, n)`
is an equivalence (`RightAction.Evaluations.toMod_isEquivalence`). The normalization of `ω` is
not used. -/
theorem exists_isRightModuleEquivalent_twistedModuleCat_proved {k : Type w} [Field k]
    [IsAlgClosed k] {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)
    (_hω : IsNormalizedMulCocycle₃ ω.1) (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction (VecG k ω) M] [IsRightModuleCategory k (VecG k ω) M]
    [IsFiniteAbelian k M] [IsSemisimple M]
    (hM : IsIndecomposableRightModuleCategory (VecG k ω) M) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsTwistedCochain ω H ψ),
      IsRightModuleEquivalent k (VecG k ω) M (TwistedModuleCat ω H ψ hψ) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : M, Simple m := by
    by_contra hcon
    refine hM.1 fun n => ?_
    obtain ⟨t, S, inj, prj, hS, -, hsum⟩ := exists_simple_retract_decomposition k n
    rw [IsZero.iff_id_eq_zero, ← hsum]
    exact Finset.sum_eq_zero fun i _ => absurd ⟨S i, hS i⟩ hcon
  have hfin : ∀ x y : M, Module.Finite k (x ⟶ y) := IsLocallyFinite.finite_hom
  have hker : HasKernels M := IsLocallyFinite.hasKernels k M
  have hend : ∀ f : m ⟶ m, ∃ r : k, f = r • 𝟙 m := fun f => by
    obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨r, hr.symm⟩
  obtain ⟨ψ, hst, hcoc⟩ := exists_cochain_stabilizer (k := k) (ω := ω) m hend
  have hψ : IsTwistedCochain ω (stabilizer k ω m) ψ := hcoc
  refine ⟨stabilizer k ω m, ψ, hψ, ?_⟩
  let _ : Fintype (stabilizer k ω m) := Fintype.ofFinite _
  let _ : MonObj (Obj.of k ω (stabilizer k ω m) Subtype.val : VecG k ω) :=
    (twistedGroupAlgebra ω (stabilizer k ω m) ψ hψ).mon
  have hA := isTwistedGroupAlgebra_twistedGroupAlgebra ω (stabilizer k ω m) ψ hψ
  obtain ⟨u, hu, hone, hmul⟩ := exists_universal_action hend hst fun a b => hA.mat_mul a b
  obtain ⟨E⟩ := nonempty_evaluations (k := k) (ω := ω) m
  have hgen : ∀ n : M, ∃ X : VecG k ω, Nonempty (Retract n (m ⊙ᵣ X)) :=
    exists_retract_action_of_indecomposable k hM m
  let F : M ⥤ TwistedModuleCat ω (stabilizer k ω m) ψ hψ := E.toMod u hone hmul
  have hadd : F.Additive := ⟨fun {X Y f g} => Mod.hom_ext _ _ (E.hom_ext (by
    change m ⊴ᵣ E.map (f + g) ≫ E.ev Y = m ⊴ᵣ (E.map f + E.map g) ≫ E.ev Y
    rw [E.map_ev, IsLinearRightAction.actionHomRight_add k m, Preadditive.add_comp, E.map_ev,
      E.map_ev, Preadditive.comp_add]))⟩
  have hlin : F.Linear k := ⟨fun {X Y} f r => Mod.hom_ext _ _ (E.hom_ext (by
    change m ⊴ᵣ E.map (r • f) ≫ E.ev Y = m ⊴ᵣ (r • E.map f) ≫ E.ev Y
    rw [E.map_ev, IsLinearRightAction.actionHomRight_smul r m, Linear.smul_comp, E.map_ev,
      Linear.comp_smul]))⟩
  exact ⟨F, E.toModRightLinear u hone hmul, hadd, hlin,
    E.toMod_isEquivalence u hone hmul hu hgen fun N =>
      ⟨core (stabilizer k ω m) N.X, hA.nonempty_iso_free_core N⟩⟩

end TensorCat

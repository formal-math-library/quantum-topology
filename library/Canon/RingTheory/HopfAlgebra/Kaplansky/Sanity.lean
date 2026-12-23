/-
Tests of `Algebra.IsOfFrobeniusType`.
-/
import Canon.Hopf.Irreducible
import Canon.RingTheory.HopfAlgebra.Kaplansky
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests of algebras of Frobenius type

The examples are the group algebra of the symmetric group on three letters and the algebra
`M₂(ℂ) × ℂ × ℂ`, whose simple module of dimension two has square not dividing the dimension six;
the counterexample is `M₂(ℂ) × ℂ`, of dimension five.
-/

namespace Algebra.Sanity

universe u v w

open Module

/-- A simple module of a finite-dimensional algebra is finite-dimensional. -/
theorem finiteDimensional_of_isSimpleModule (k : Type u) (A : Type v) [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (V : Type w) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [IsSimpleModule A V] : FiniteDimensional k V :=
  Module.Finite.trans A V

/-- The condition holds for simple modules in every universe. -/
theorem isOfFrobeniusType_iff (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] :
    IsOfFrobeniusType k A ↔
      (∀ (V : Type max v w) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V],
        IsSimpleModule A V → FiniteDimensional k V ∧ finrank k V ∣ finrank k A) := by
  constructor
  · intro h V _ _ _ _ hV
    refine ⟨finiteDimensional_of_isSimpleModule k A V, ?_⟩
    have := IsSimpleModule.nontrivial A V
    obtain ⟨m, hm⟩ := exists_ne (0 : V)
    have hsurj := IsSimpleModule.toSpanSingleton_surjective A hm
    let e := LinearMap.quotKerEquivOfSurjective (LinearMap.toSpanSingleton A V m) hsurj
    have hdim : finrank k (A ⧸ LinearMap.ker (LinearMap.toSpanSingleton A V m)) = finrank k V :=
      (e.restrictScalars k).finrank_eq
    exact hdim ▸ h _ (IsSimpleModule.congr e)
  · intro h V _ _ _ _ hV
    let e : ULift.{w} V ≃ₗ[A] V := ULift.moduleEquiv
    have hdim : finrank k (ULift.{w} V) = finrank k V := (e.restrictScalars k).finrank_eq
    exact hdim ▸ (h (ULift.{w} V) (IsSimpleModule.congr e)).2

/-- The condition is the one on irreducible representations `ρ : A →ₐ[k] Module.End k V`. -/
theorem isOfFrobeniusType_iff_isIrreducibleRep (k : Type u) (A : Type v) [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] :
    IsOfFrobeniusType k A ↔
      (∀ (V : Type v) [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V),
        Hopf.IsIrreducibleRep ρ → finrank k V ∣ finrank k A) := by
  constructor
  · intro h V _ _ ρ hρ
    let : Module A V := Module.compHom V (ρ : A →+* Module.End k V)
    have : IsScalarTower k A V := ⟨fun c a x => show ρ (c • a) x = c • ρ a x by
      rw [map_smul, LinearMap.smul_apply]⟩
    have := hρ.1
    have : Nontrivial (Submodule A V) := (Submodule.nontrivial_iff A).2 hρ.1
    refine h V ((isSimpleModule_iff A V).2 ⟨fun W => ?_⟩)
    rcases hρ.2 (W.restrictScalars k) (fun a x hx => W.smul_mem a hx) with h0 | h0
    · exact Or.inl (Submodule.restrictScalars_injective k A V
        (h0.trans (Submodule.restrictScalars_bot k A V).symm))
    · exact Or.inr (Submodule.restrictScalars_injective k A V
        (h0.trans (Submodule.restrictScalars_top k A V).symm))
  · intro h V _ _ _ _ hV
    refine h V (Algebra.lsmul k k V) ⟨IsSimpleModule.nontrivial A V, fun W hW => ?_⟩
    let W' : Submodule A V := { W with smul_mem' := fun a x hx => hW a x hx }
    rcases eq_bot_or_eq_top W' with h0 | h0
    · exact Or.inl ((congrArg (Submodule.restrictScalars k) h0).trans
        (Submodule.restrictScalars_bot k A V))
    · exact Or.inr ((congrArg (Submodule.restrictScalars k) h0).trans
        (Submodule.restrictScalars_top k A V))

/-- Over an algebraically closed field the square of the dimension of a simple module is at most
the dimension of the algebra. -/
theorem sq_finrank_le (k : Type u) (A : Type v) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (V : Type w) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [IsSimpleModule A V] : finrank k V ^ 2 ≤ finrank k A := by
  have := finiteDimensional_of_isSimpleModule k A V
  have hsurj : Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) := by
    intro f
    have hbij := IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := A) (V := V) k
    have : Module.Finite (Module.End A V) V := Module.Finite.of_restrictScalars_finite k _ _
    let g : Module.End (Module.End A V) V :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun φ v => by
          obtain ⟨c, rfl⟩ := hbij.2 φ
          simp }
    obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := V) g
    exact ⟨a, LinearMap.ext fun v => congr($ha v)⟩
  have := LinearMap.finrank_le_finrank_of_surjective
    (f := (Algebra.lsmul k k V : A →ₐ[k] Module.End k V).toLinearMap) hsurj
  rwa [Module.finrank_linearMap, ← sq] at this

/-- An algebra of dimension six over `ℂ` is of Frobenius type: its simple modules have dimension
one or two. -/
theorem isOfFrobeniusType_of_finrank_eq_six (A : Type v) [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (hA : finrank ℂ A = 6) : IsOfFrobeniusType ℂ A := by
  intro V _ _ _ _ hV
  have := finiteDimensional_of_isSimpleModule ℂ A V
  have := IsSimpleModule.nontrivial A V
  have hle := sq_finrank_le ℂ A V
  have hpos : 0 < finrank ℂ V := finrank_pos
  rw [hA] at hle ⊢
  have h2 : finrank ℂ V ≤ 2 := by nlinarith
  interval_cases finrank ℂ V <;> decide

/-- The group algebra of the symmetric group on three letters, a semisimple Hopf algebra of
dimension six, is of Frobenius type. -/
theorem isOfFrobeniusType_monoidAlgebra_perm :
    IsSemisimpleRing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      IsOfFrobeniusType ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  ⟨inferInstance, isOfFrobeniusType_of_finrank_eq_six _ (by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℂ)]
    simp [Fintype.card_perm, Nat.factorial])⟩

/-- The projection to a factor makes a module over that factor a module over the product, and a
simple module stays simple. -/
theorem isSimpleModule_compHom_fst {A B V : Type*} [Ring A] [Ring B] [AddCommGroup V]
    [Module A V] [IsSimpleModule A V] :
    let : Module (A × B) V := Module.compHom V (RingHom.fst A B)
    IsSimpleModule (A × B) V := by
  let f := RingHom.fst A B
  let : Module (A × B) V := Module.compHom V f
  have : RingHomSurjective f := ⟨fun a => ⟨(a, 0), rfl⟩⟩
  let g : V →ₛₗ[f] V :=
    { toFun := _root_.id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (g.isSimpleModule_iff_of_bijective Function.bijective_id).2 inferInstance

/-- The plane is a simple module over its endomorphisms. -/
theorem isSimpleModule_end_plane :
    IsSimpleModule (Module.End ℂ (Fin 2 → ℂ)) (Fin 2 → ℂ) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun v hv w => ?_⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  exact ⟨φ.smulRight ((φ v)⁻¹ • w), by simp [hφ]⟩

/-- The algebra `M₂(ℂ) × ℂ × ℂ`, of dimension six, is of Frobenius type, has a simple module of
dimension two, and the square of two does not divide six. -/
theorem isOfFrobeniusType_endProd :
    IsOfFrobeniusType ℂ (Module.End ℂ (Fin 2 → ℂ) × ℂ × ℂ) ∧
      (∃ V : ModuleCat.{0} (Module.End ℂ (Fin 2 → ℂ) × ℂ × ℂ),
        IsSimpleModule (Module.End ℂ (Fin 2 → ℂ) × ℂ × ℂ) V ∧
          let : Module ℂ V := Module.compHom V
            (algebraMap ℂ (Module.End ℂ (Fin 2 → ℂ) × ℂ × ℂ))
          finrank ℂ V = 2) ∧
      ¬ 2 ^ 2 ∣ finrank ℂ (Module.End ℂ (Fin 2 → ℂ) × ℂ × ℂ) := by
  have h6 : finrank ℂ (Module.End ℂ (Fin 2 → ℂ) × ℂ × ℂ) = 6 := by
    simp [Module.finrank_linearMap]
  refine ⟨isOfFrobeniusType_of_finrank_eq_six _ h6, ?_, by rw [h6]; decide⟩
  let := isSimpleModule_end_plane
  let : Module (Module.End ℂ (Fin 2 → ℂ) × ℂ × ℂ) (Fin 2 → ℂ) :=
    Module.compHom _ (RingHom.fst (Module.End ℂ (Fin 2 → ℂ)) (ℂ × ℂ))
  refine ⟨ModuleCat.of _ (Fin 2 → ℂ), isSimpleModule_compHom_fst, ?_⟩
  exact (Module.finrank_fin_fun ℂ)

/-- The algebra `M₂(ℂ) × ℂ`, of dimension five, is not of Frobenius type: the plane is a simple
module of dimension two. -/
theorem not_isOfFrobeniusType_endProd :
    ¬ IsOfFrobeniusType ℂ (Module.End ℂ (Fin 2 → ℂ) × ℂ) := by
  intro h
  let := isSimpleModule_end_plane
  let : Module (Module.End ℂ (Fin 2 → ℂ) × ℂ) (Fin 2 → ℂ) :=
    Module.compHom _ (RingHom.fst (Module.End ℂ (Fin 2 → ℂ)) ℂ)
  have : IsScalarTower ℂ (Module.End ℂ (Fin 2 → ℂ) × ℂ) (Fin 2 → ℂ) :=
    ⟨fun _ _ _ => rfl⟩
  have := h (Fin 2 → ℂ) isSimpleModule_compHom_fst
  simp [Module.finrank_linearMap] at this

end Algebra.Sanity

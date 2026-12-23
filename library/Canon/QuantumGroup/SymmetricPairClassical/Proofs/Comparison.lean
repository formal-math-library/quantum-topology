/-
The involution against its form in terms of words.
-/
import Canon.Lemmas.FurtherTheory.ClassicalLimit.SpecialisationIso
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.Involution

/-!
# The involution by generators

* `QuantumGroup.CartanDatum.isSymmetricPairInvolution_iff`: the involution by the classical braid
  operators is the one read off from the specialisation of `T_(w_X)`.
-/

noncomputable section

namespace QuantumGroup

open FurtherTheory (classicalRing classicalEval)
open FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

namespace CartanDatum

variable (hC : C.IsFiniteType)

/-- `t_j` has the values of the classical braid operator at `j`. -/
theorem isClassicalBraidOperator_braidLieEquiv (j : I) :
    C.IsClassicalBraidOperator j (C.braidLieEquiv hC j).toLieHom :=
  ⟨C.braidLieEquiv_E_self hC j, C.braidLieEquiv_F_self hC j, fun _ h =>
    ⟨C.braidLieEquiv_E_of_ne hC h, C.braidLieEquiv_F_of_ne hC h⟩⟩

/-- An operator with the values of the classical braid operator at `i` is `t_i`. -/
theorem IsClassicalBraidOperator.eq_braidLieEquiv {i : I}
    {T : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (h : C.IsClassicalBraidOperator i T) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    T x = C.braidLieEquiv hC i x := by
  refine LieHom.congr_fun (C.lieHom_ext_serre (φ := T) (ψ := (C.braidLieEquiv hC i).toLieHom)
    (fun j => ?_) fun j => ?_) x
  · rcases eq_or_ne i j with rfl | hij
    · exact h.1.trans (C.braidLieEquiv_E_self hC i).symm
    · exact (h.2.2 j hij).1.trans (C.braidLieEquiv_E_of_ne hC hij).symm
  · rcases eq_or_ne i j with rfl | hij
    · exact h.2.1.trans (C.braidLieEquiv_F_self hC i).symm
    · exact (h.2.2 j hij).2.trans (C.braidLieEquiv_F_of_ne hC hij).symm

/-- The composite of classical braid operators along a word is `t_w`. -/
theorem foldr_eq_braidLieWord {X : Set I} {w : List I} (hw : ∀ j ∈ w, j ∈ X)
    {T : I → (Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan)}
    (hT : ∀ j ∈ X, C.IsClassicalBraidOperator j (T j)) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    w.foldr (fun j y => T j y) x = C.braidLieWord hC w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.foldr_cons, ih fun j hj => hw j (List.mem_cons_of_mem _ hj),
      (hT i (hw i List.mem_cons_self)).eq_braidLieEquiv hC, braidLieWord_cons_apply]

variable {X : Set I} {τ : Equiv.Perm I} {s : I → ℂ}
  {sp : Uq.classicalForm C →+* C.Enveloping}
  {θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}

include hC in
/-- The composite `Ad s ∘ t_w ∘ τ ∘ ω` is the involution read off from the specialisation of
`T_(w_X)`, for a `τ` that preserves the symmetrisers. -/
theorem isSymmetricPairInvolution_iff (hsp : Uq.IsQuotientSpecialisation C sp)
    (hd : ∀ i, C.d (τ i) = C.d i) :
    C.IsSymmetricPairInvolution X τ s θ ↔ C.IsAdmissiblePair X τ ∧
      C.IsTwistingCharacter X τ s ∧ IsWordInvolution C X τ (C.longestWordOf X) s sp θ := by
  constructor
  · rintro ⟨hadm, hs, ω, π, a, T, hω, hπ, ha, hT, hθ⟩
    have hw := C.isLongestWordIn_longestWordOf hadm.exists_isLongestWordIn
    have hF : C.IsFormAdmissiblePair X τ := ⟨hadm, hd⟩
    obtain ⟨θ₀, hθ₀, hval, -⟩ := exists_isWordInvolution hC hsp hF hw hs.2
    suffices h : θ = θ₀ from ⟨hadm, hs, h ▸ hθ₀⟩
    have eω : ω = C.chevalleyLieHom := C.lieHom_ext_serre
      (fun i => (hω i).1.trans (C.chevalleyLieHom_gen i).2.1.symm)
      fun i => (hω i).2.1.trans (C.chevalleyLieHom_gen i).2.2.symm
    have eπ : π = C.permLieHom hF.isFormAutomorphism := C.lieHom_ext_serre
      (fun i => (hπ i).1.trans (C.permLieHom_gen hF.isFormAutomorphism i).2.1.symm)
      fun i => (hπ i).2.1.trans (C.permLieHom_gen hF.isFormAutomorphism i).2.2.symm
    let c : I → ℂˣ := fun i => Units.mk0 (s i) (hs.2.1 i)
    have ea : a = Canon.SerreAlgebra.lift (C.isSerreFamily_torus c) := C.lieHom_ext_serre
      (fun i => (ha i).1.trans (C.torusAut_gen c i).2.1.symm)
      fun i => (ha i).2.1.trans <| Eq.trans (by simp [c]; rfl) (C.torusAut_gen c i).2.2.symm
    refine LieEquiv.ext fun x => ?_
    rw [hθ _ hw, hval, involutionHom_apply, foldr_eq_braidLieWord hC hw.1 hT, eω, eπ, ea]
    rfl
  · rintro ⟨hadm, hs, hθ⟩
    have hw := C.isLongestWordIn_longestWordOf hadm.exists_isLongestWordIn
    have hF : C.IsFormAdmissiblePair X τ := ⟨hadm, hd⟩
    obtain ⟨θ₀, hθ₀, hval, -⟩ := exists_isWordInvolution hC hsp hF hw hs.2
    obtain rfl := hθ.unique hC hθ₀
    let c : I → ℂˣ := fun i => Units.mk0 (s i) (hs.2.1 i)
    refine ⟨hadm, hs, C.chevalleyLieHom, C.permLieHom hF.isFormAutomorphism,
      Canon.SerreAlgebra.lift (C.isSerreFamily_torus c),
      fun j => (C.braidLieEquiv hC j).toLieHom,
      fun i => ⟨(C.chevalleyLieHom_gen i).2.1, (C.chevalleyLieHom_gen i).2.2,
        (C.chevalleyLieHom_gen i).1⟩,
      fun i => ⟨(C.permLieHom_gen hF.isFormAutomorphism i).2.1,
        (C.permLieHom_gen hF.isFormAutomorphism i).2.2,
        (C.permLieHom_gen hF.isFormAutomorphism i).1⟩,
      fun i => ⟨(C.torusAut_gen c i).2.1, (C.torusAut_gen c i).2.2.trans (by simp [c]; rfl),
        (C.torusAut_gen c i).1⟩,
      fun j _ => isClassicalBraidOperator_braidLieEquiv hC j, fun w' hw' x => ?_⟩
    rw [hval, involutionHom_apply,
      foldr_eq_braidLieWord hC hw'.1 fun j _ => isClassicalBraidOperator_braidLieEquiv hC j,
      C.braidLieWord_eq_of_isLongestWordIn hC hsp hw' hw]
    rfl

end CartanDatum

end QuantumGroup

end

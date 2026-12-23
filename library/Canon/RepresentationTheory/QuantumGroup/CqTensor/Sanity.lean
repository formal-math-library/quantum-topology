import Canon.RepresentationTheory.QuantumGroup.CqTensor
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Canon.Models.QuantumSl2.Bridge
import Canon.Models.QuantumSl2.LusztigHopf
import Mathlib.Algebra.AffineMonoid.UniqueSums

noncomputable section
open CategoryTheory MonoidalCategory QuantumGroup Matrix.SpecialLinearGroup
open scoped TensorProduct

namespace QuantumGroup.CqTensor.Sanity

attribute [-instance] RingQuot.instAlgebra

section Generic
variable {k : Type} [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)
  [HopfAlgebra k (UqAt A d q)] [UqAt.IsStandardHopf A d q]

/-- Under the standard Hopf structure, `E_i` acts on `X ⊗ Y` by `E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem tensor_E_tmul (X Y : HopfAlgebra.FDRep k (UqAt A d q)) (i : I) (x : X) (y : Y) :
    (X ⊗ Y).ρ (UqAt.gen A d q (.E i)) (x ⊗ₜ y) = X.ρ (UqAt.gen A d q (.E i)) x ⊗ₜ y +
      X.ρ (UqAt.gen A d q (.K i)) x ⊗ₜ Y.ρ (UqAt.gen A d q (.E i)) y := by
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map
    X.ρ Y.ρ (Bialgebra.comulAlgHom k _ (UqAt.gen A d q (.E i)))) (x ⊗ₜ y) = _
  rw [Bialgebra.comulAlgHom_apply, UqAt.IsStandardHopf.comul_E (A := A) (d := d) (q := q) i,
    map_add, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
    LinearMap.add_apply, Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.AlgebraTensorModule.map_tmul]
  rfl

omit [UqAt.IsStandardHopf A d q] in
/-- Degenerate case (`I = ∅`): every finite-dimensional module is of type I. -/
theorem isTypeIRep_of_isEmpty [IsEmpty I] (X : HopfAlgebra.FDRep k (UqAt A d q)) :
    isTypeIRep A d q X :=
  fun _ => AddSubmonoid.subset_closure ⟨fun _ => 0, fun i => isEmptyElim i⟩

omit [UqAt.IsStandardHopf A d q] in
/-- Non-instance: if every `K_i` acts by a scalar `c` that is no power of any `q_i` (a module of
type II, `c = -1` for `q` not a root of unity), a type I module is zero. -/
theorem subsingleton_of_isTypeIRep [Nonempty I] (X : HopfAlgebra.FDRep k (UqAt A d q)) (c : k)
    (hK : ∀ i, X.ρ (UqAt.gen A d q (.K i)) = c • 1)
    (hc : ∀ i (n : ℤ), c ≠ (((q ^ d i) ^ n : kˣ) : k)) (hX : isTypeIRep A d q X) :
    Subsingleton X := by
  have h0 (v : X) (hv : v ∈ AddSubmonoid.closure {v : X | ∃ n : I → ℤ, ∀ i,
      X.ρ (UqAt.gen A d q (.K i)) v = (((q ^ d i) ^ n i : kˣ) : k) • v}) : v = 0 := by
    induction hv using AddSubmonoid.closure_induction with
    | zero => rfl
    | add v w _ _ h h' => rw [h, h', add_zero]
    | mem v hv =>
      obtain ⟨n, hn⟩ := hv
      obtain ⟨i⟩ := ‹Nonempty I›
      have := hn i
      rw [hK i, LinearMap.smul_apply, Module.End.one_apply, ← sub_eq_zero, ← sub_smul,
        smul_eq_zero] at this
      exact this.resolve_left (sub_ne_zero.2 (hc i (n i)))
  exact ⟨fun x y => by rw [h0 x (hX x), h0 y (hX y)]⟩

/-- The fiber functor sends `X` to its underlying space (so it has its dimension). -/
theorem finrank_fiberFunctor_obj [IsMinimalSymmetriser A d] (X : CqHopf A d q) :
    Module.finrank k ((CqHopf.fiberFunctor A d q).obj X) = Module.finrank k X.obj := rfl

end Generic

/-- Degenerate case (`I = ∅`): every `d` is the minimal symmetriser. -/
theorem isMinimalSymmetriser_of_isEmpty {I : Type} [IsEmpty I] (A : Matrix I I ℤ) (d : I → ℕ) :
    IsMinimalSymmetriser A d :=
  { symm := fun i => isEmptyElim i
    pos := fun i => isEmptyElim i
    minimal := fun _ _ _ i => isEmptyElim i }

/-- `B₂ = ((2, -2), (-1, 2))` has the minimal symmetriser `(1, 2)`: a symmetriser `d'` has
`d'₁ = 2 d'₀`. -/
theorem isMinimalSymmetriser_B_two : IsMinimalSymmetriser (CartanMatrix.B 2) ![1, 2] :=
  { symm := by decide
    pos := by decide
    minimal := fun d' hpos hsymm i => by
      have h := hsymm 0 1
      have h0 := hpos 0
      simp only [CartanMatrix.B, Matrix.of_apply] at h
      fin_cases i
      · exact h0
      · change 2 ≤ d' 1
        norm_num at h
        omega }

/-- Non-instance: `(1, 1)` does not symmetrise `B₂` (`1 · (-2) ≠ 1 · (-1)`). -/
theorem not_isMinimalSymmetriser_B_two_one : ¬ IsMinimalSymmetriser (CartanMatrix.B 2) ![1, 1] :=
  fun h => absurd (h.symm 0 1) (by decide)

/-- Non-instance: `d = 0` symmetrises `A₁ = (2)` but is not positive. -/
theorem not_isMinimalSymmetriser_zero : ¬ IsMinimalSymmetriser (CartanMatrix.A 1) 0 :=
  fun h => absurd (h.pos 0) (lt_irrefl 0)

/-- Non-instance: `d = 2` symmetrises `A₁ = (2)` (there `C_q(G)` would be the category of
`U_{q²}(sl₂)`), but the positive symmetriser `1` lies below it. -/
theorem not_isMinimalSymmetriser_two : ¬ IsMinimalSymmetriser (CartanMatrix.A 1) (fun _ => 2) :=
  fun h => absurd (h.minimal 1 (fun _ => Nat.one_pos)
    (isMinimalSymmetriser_cartanA 1).symm 0) (by decide)

/-- For `A₂` every positive symmetriser is at least `1 = d`, through the instance on `A_n`. -/
theorem one_le_of_symmetriser_cartanA_two (d' : Fin 2 → ℕ) (hpos : ∀ i, 0 < d' i)
    (hsymm : ∀ i j, (d' i : ℤ) * CartanMatrix.A 2 i j = d' j * CartanMatrix.A 2 j i) (i : Fin 2) :
    1 ≤ d' i :=
  IsMinimalSymmetriser.minimal (A := CartanMatrix.A 2) (d := 1) d' hpos hsymm i

end QuantumGroup.CqTensor.Sanity

namespace QuantumGroup.CqTensor.Sanity

/-- The Hopf structure of the support model `U_q(sl₂)` carried to the library's
`Uqsl2 q = UqAt (2) 1 q` along `ω` (`E ↔ F`, `K ↔ K⁻¹`) followed by the match of generators:
`Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, `K` grouplike. No hypothesis on the field or
on `q`. -/
abbrev rankOneHopf {k : Type} [Field k] (q : kˣ) : HopfAlgebra k (Uqsl2 q) :=
  UqSl2.HopfTransport.transportHopfAlgebra ((UqSl2.omegaEquiv q).trans (UqSl2.equivUqsl2 q))

/-- The carrying map sends the generator `g` of the model to the library generator of `ω g`. -/
theorem rankOneSwap_gen {k : Type} [Field k] (q : kˣ) (g : UqSl2.Gen) :
    (UqSl2.omegaEquiv q).trans (UqSl2.equivUqsl2 q) (UqSl2.gen g) =
      UqSl2.LibraryPresentation.lgen q (UqSl2.LibraryPresentation.toGen (UqSl2.omegaGen g)) := by
  rw [AlgEquiv.trans_apply, UqSl2.omegaEquiv_apply, UqSl2.omega_gen, UqSl2.equivUqsl2_gen]

/-- Under `rankOneHopf q` the rank-one presentation satisfies `UqAt.IsStandardHopf`, over every
field and for every unit `q`, roots of unity included. -/
theorem isStandardHopf_rankOneHopf {k : Type} [Field k] (q : kˣ) :
    letI := rankOneHopf q
    UqAt.IsStandardHopf (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q := by
  let _ := rankOneHopf q
  have hE : UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q (.E ()) =
      (UqSl2.omegaEquiv q).trans (UqSl2.equivUqsl2 q) (UqSl2.gen .F) := by
    rw [rankOneSwap_gen]; rfl
  have hF : UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q (.F ()) =
      (UqSl2.omegaEquiv q).trans (UqSl2.equivUqsl2 q) (UqSl2.gen .E) := by
    rw [rankOneSwap_gen]; rfl
  have hK : UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q (.K ()) =
      (UqSl2.omegaEquiv q).trans (UqSl2.equivUqsl2 q) (UqSl2.gen .Kinv) := by
    rw [rankOneSwap_gen]; rfl
  have hKinv : UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q (.Kinv ()) =
      (UqSl2.omegaEquiv q).trans (UqSl2.equivUqsl2 q) (UqSl2.gen .K) := by
    rw [rankOneSwap_gen]; rfl
  refine
    { algebra_eq := rfl
      isGroupLikeElem_K := fun _ => ⟨?_, ?_⟩
      isGroupLikeElem_Kinv := fun _ => ⟨?_, ?_⟩
      comul_E := fun _ => ?_
      comul_F := fun _ => ?_
      counit_E := fun _ => ?_
      counit_F := fun _ => ?_ }
  · rw [hK, UqSl2.HopfTransport.transport_counit_apply, UqSl2.counit_gen]; rfl
  · rw [hK, UqSl2.HopfTransport.transport_comul_apply, UqSl2.comul_gen]; rfl
  · rw [hKinv, UqSl2.HopfTransport.transport_counit_apply, UqSl2.counit_gen]; rfl
  · rw [hKinv, UqSl2.HopfTransport.transport_comul_apply, UqSl2.comul_gen]; rfl
  · rw [hE, hK, UqSl2.HopfTransport.transport_comul_apply, UqSl2.comul_gen]
    simp [UqSl2.comulGen, TensorProduct.map_tmul]
  · rw [hF, hKinv, UqSl2.HopfTransport.transport_comul_apply, UqSl2.comul_gen]
    simp [UqSl2.comulGen, TensorProduct.map_tmul]
  · rw [hE, UqSl2.HopfTransport.transport_counit_apply, UqSl2.counit_gen]; rfl
  · rw [hF, UqSl2.HopfTransport.transport_counit_apply, UqSl2.counit_gen]; rfl

/-- Regime: over `ℂ`, at `q = i` (a primitive fourth root of unity, `i⁴ = 1`), the rank-one
presentation `A = (2)`, `d = 1` carries a Hopf structure satisfying `UqAt.IsStandardHopf`
(`rankOneHopf`). Pins that the class is inhabited beyond rank `0`, at a root of unity too.
Catalogue: qt-con-tensor-category-c-q-g-of-hopf-modules. -/
theorem isStandardHopf_uqsl2_rootOfUnity :
    letI := rankOneHopf (Units.mk0 Complex.I Complex.I_ne_zero)
    UqAt.IsStandardHopf (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1
      (Units.mk0 Complex.I Complex.I_ne_zero) :=
  isStandardHopf_rankOneHopf _

end QuantumGroup.CqTensor.Sanity


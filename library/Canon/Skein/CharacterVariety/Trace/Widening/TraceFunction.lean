import Canon.Skein.CharacterVariety.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein.TraceFunctionWidening

section General

variable {R : Type*} [CommRing R] {n : ℕ} {G : Type*} [Group G]

/-- Evaluation `Rep_n^R(G)^{GL_n(R)}/√0 → S` at a representation `ρ : G → SL_n(S)` into a
reduced `R`-algebra `S`: the map induced by `h_ρ` on the invariant ring, which kills the
nilradical because `S` is reduced.

See more: Sikora, SL_n-character varieties as spaces of graphs, p. 29, prose.
Catalogue: qt-not-trace-function. -/
def evalReduced {S : Type*} [CommRing S] [Algebra R S] [IsReduced S] (ρ : G →* SL(n, S)) :
    ReducedCharacterRing R n G →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ ((SLRepRing.lift ρ).comp (characterRing R n G).val) fun _ ha =>
    ((mem_nilradical.1 ha).map _).eq_zero

/-- Evaluation at `ρ` sends `χ_g` to `Tr ρ(g)`.

See more: Sikora, SL_n-character varieties as spaces of graphs, p. 29, prose.
Catalogue: qt-not-trace-function. -/
theorem evalReduced_traceFunction {S : Type*} [CommRing S] [Algebra R S] [IsReduced S]
    (ρ : G →* SL(n, S)) (g : G) :
    evalReduced ρ (traceFunction R n G g) = (ρ g : Matrix (Fin n) (Fin n) S).trace := by
  change SLRepRing.lift ρ
    (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace = _
  rw [AddMonoidHom.map_trace]
  congr 1
  ext i j
  exact aeval_X (R := R)
    (fun y : G × Fin n × Fin n => (ρ y.1 : Matrix (Fin n) (Fin n) S) y.2.1 y.2.2) (g, i, j)

end General

/-- `D = diag(2, 1/2) ∈ SL₂(ℚ)`.

See more: Sikora, SL_n-character varieties as spaces of graphs, p. 29, prose.
Catalogue: qt-not-trace-function. -/
def diagRat : SL(2, ℚ) := ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two]⟩

/-- The declaration at an instance outside the print: over `ℚ`, `χ_D ∈
ReducedCharacterRing ℚ 2 SL₂(ℚ)` takes the value `Tr D = 5/2` at the tautological
representation.
See more: Sikora, SL_n-character varieties as spaces of graphs, p. 29, prose.
Catalogue: qt-not-trace-function. -/
theorem evalReduced_id_traceFunction_diagRat :
    evalReduced (R := ℚ) (MonoidHom.id SL(2, ℚ)) (traceFunction ℚ 2 SL(2, ℚ) diagRat) = 5 / 2 := by
  rw [evalReduced_traceFunction]
  change (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ).trace = 5 / 2
  norm_num [trace_fin_two]

/-- The declaration at an instance outside the print: over `ℚ`, the trace function `χ_D` of
`D = diag(2, 1/2)` is not the constant `2`.
See more: Sikora, SL_n-character varieties as spaces of graphs, p. 29, prose.
Catalogue: qt-not-trace-function. -/
theorem traceFunction_diagRat_ne_two : traceFunction ℚ 2 SL(2, ℚ) diagRat ≠ 2 := by
  intro h
  have h1 := congrArg (evalReduced (R := ℚ) (MonoidHom.id SL(2, ℚ))) h
  rw [evalReduced_id_traceFunction_diagRat, map_ofNat] at h1
  norm_num at h1

/-- The dropped assumption fails at that instance: `ℚ` is not algebraically closed (`-1` is not
a square in `ℚ`).
See more: Sikora, SL_n-character varieties as spaces of graphs, p. 29, prose.
Catalogue: qt-not-trace-function. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  nlinarith [mul_self_nonneg z]

/-- `D = diag(2, 1/2) ∈ SL₂(ℂ)`.

See more: Sikora, SL_n-character varieties as spaces of graphs, p. 29, prose.
Catalogue: qt-not-trace-function. -/
def diagComplex : SL(2, ℂ) := ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two]⟩

/-- The printed case back: `K = ℂ` is algebraically closed of characteristic `0`, `G = ℤ` is
finitely generated, and at the representation `k ↦ D^k`, `D = diag(2, 1/2)`, the function `χ_1`
takes the value `χ(1) = Tr D = 5/2`.
See more: Sikora, SL_n-character varieties as spaces of graphs, p. 29, prose.
Catalogue: qt-not-trace-function. -/
theorem printed_case_complex_int :
    IsAlgClosed ℂ ∧ CharZero ℂ ∧ Group.FG (Multiplicative ℤ) ∧
      evalReduced (R := ℂ) (zpowersHom SL(2, ℂ) diagComplex)
        (traceFunction ℂ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1)) = 5 / 2 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [evalReduced_traceFunction, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  change (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ).trace = 5 / 2
  norm_num [trace_fin_two]

end Skein.TraceFunctionWidening

end

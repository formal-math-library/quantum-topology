import Canon.RepresentationTheory.Modular.SemisimplifiedReduction
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.SimpleModule.Basic

open IsLocalRing

namespace Representation.SemisimplifiedReductionSanity

section Plumbing

variable (O E : Type*) [CommRing O] [Field E] [Algebra O E]

/-- The representation of `Oˣ` on the line `E` in which `u` acts by multiplication by `u`. -/
def unitChar : Representation E Oˣ E where
  toFun u := algebraMap O E (u : O) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [Algebra.smul_def, mul_comm]

/-- `u ∈ Oˣ` acts on `E` through `unitChar` as the scalar `u`. -/
theorem unitChar_apply (u : Oˣ) (v : E) : unitChar O E u v = (u : O) • v := by
  simp [unitChar, Algebra.smul_def]

/-- `O·1 ⊆ E` is an `O`-lattice in the line `E`. -/
instance isLattice_span_one : (Submodule.span O {(1 : E)}).IsLattice E where
  fg := Submodule.fg_span_singleton 1
  span_eq_top := by rw [Submodule.span_span_of_tower]; exact Ideal.span_singleton_one

/-- `O·1 ⊆ E` is stable under `unitChar`. -/
theorem span_one_stable :
    ∀ u, ∀ v ∈ Submodule.span O {(1 : E)}, unitChar O E u v ∈ Submodule.span O {(1 : E)} :=
  fun u v hv => by rw [unitChar_apply]; exact Submodule.smul_mem _ _ hv

end Plumbing

section Factor

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Each factor `sᵢ₊₁/sᵢ` of a composition series of submodules is a simple module.
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
theorem isSimpleModule_factor (s : CompositionSeries (Submodule R M)) (i : Fin s.length) :
    IsSimpleModule R (s.factor i) := by
  have h : s i.castSucc ⋖ s i.succ := s.step i
  exact (covBy_iff_quot_is_simple h.le).mp h

/-- Agreement with Mathlib's `ModuleCat.of`: the factor is the bundled quotient `sᵢ₊₁/sᵢ` (not the
term `sᵢ₊₁` of the series).
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
theorem factor_eq_of (s : CompositionSeries (Submodule R M)) (i : Fin s.length) :
    s.factor i = ModuleCat.of R (↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype) :=
  rfl

end Factor

section General

variable {E G V : Type*} [Field E] [Monoid G] [AddCommGroup V] [Module E V]
  {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O E] [Module O V] [IsScalarTower O E V]
  (ρ : Representation E G V) (L : Submodule O V) [L.IsLattice E] (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)

/-- The reduction `L/𝔪L` of a lattice `L` in a nonzero representation is nonzero (Nakayama:
`L` is finitely generated and nonzero since it spans `V`).
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
theorem nontrivial_latticeReduction [Nontrivial V] :
    Nontrivial (ρ.latticeReduction L hL).asModule := by
  show Nontrivial (L ⧸ (maximalIdeal O • ⊤ : Submodule O L))
  rw [Submodule.Quotient.nontrivial_iff]
  intro h
  have htop : (⊤ : Submodule O L) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal O) ⊤ Module.Finite.fg_top h.ge
      (maximalIdeal_le_jacobson ⊥)
  have hsub : Subsingleton L :=
    (Submodule.subsingleton_iff O).mp (subsingleton_iff_bot_eq_top.mp htop.symm)
  have hbot : L = ⊥ := Submodule.eq_bot_of_subsingleton
  have hspan := Submodule.IsLattice.span_eq_top (A := E) (M := L)
  rw [hbot, Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
  exact bot_ne_top hspan

/-- The semisimplified reduction is a semisimple `F[G]`-module, for every composition series.
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
theorem isSemisimpleModule_semisimplifiedReduction
    (s : {s : CompositionSeries (Submodule (MonoidAlgebra (O ⧸ maximalIdeal O) G)
      (ρ.latticeReduction L hL).asModule) // s.head = ⊥ ∧ s.last = ⊤}) :
    IsSemisimpleModule (MonoidAlgebra (O ⧸ maximalIdeal O) G)
      (ρ.semisimplifiedReduction L hL s) := by
  have (i : Fin s.1.length) := isSimpleModule_factor s.1 i
  infer_instance

/-- The semisimplified reduction of a lattice in a nonzero representation is nonzero: a
composition series of the nonzero module `L/𝔪L` from `0` to `L/𝔪L` has a first (simple) factor.
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
theorem nontrivial_semisimplifiedReduction [Nontrivial V] :
    ∀ s, Nontrivial (ρ.semisimplifiedReduction L hL s) := by
  intro s
  obtain ⟨s, h0, h1⟩ := s
  rcases Nat.eq_zero_or_pos s.length with hl | hl
  · exfalso
    have h0l : (0 : Fin (s.length + 1)) = Fin.last s.length := Fin.ext (by simp [hl])
    have hs : s.head = s.last := by simp only [RelSeries.head, RelSeries.last, h0l]
    rw [h0, h1] at hs
    have := nontrivial_latticeReduction ρ L hL
    exact not_subsingleton (ρ.latticeReduction L hL).asModule
      ((Submodule.subsingleton_iff _).mp (subsingleton_iff_bot_eq_top.mp hs))
  · have := isSimpleModule_factor s ⟨0, hl⟩
    have := IsSimpleModule.nontrivial (MonoidAlgebra (O ⧸ maximalIdeal O) G) (s.factor ⟨0, hl⟩)
    exact Pi.nontrivial_at (f := fun i : Fin s.length => s.factor i) ⟨0, hl⟩

end General

section UnitLattice

variable {O E : Type*} [CommRing O] [IsLocalRing O] [Field E] [Algebra O E]

/-- On the lattice `O·1` of the line `E` on which `u ∈ Oˣ` acts by multiplication, `u`
acts on the reduction `O·1/𝔪·(O·1)` by its residue `ū ∈ O/𝔪` (not trivially).
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
theorem latticeReduction_unitChar_apply (u : Oˣ) (x : Submodule.span O {(1 : E)}) :
    (unitChar O E).latticeReduction _ (span_one_stable O E) u (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk (maximalIdeal O) (u : O) • Submodule.Quotient.mk
        (p := (maximalIdeal O • ⊤ : Submodule O (Submodule.span O {(1 : E)}))) x := by
  rw [Module.Quotient.mk_smul_mk]
  simp only [latticeReduction, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.reduceModIdeal_apply]
  exact congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext (unitChar_apply O E u x))

/-- The semisimplified reduction of the lattice `O·1` in the line `E` (with `Oˣ` acting by
multiplication) is nonzero for every composition series, not the empty product.
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
theorem nontrivial_semisimplifiedReduction_unitChar :
    ∀ s, Nontrivial ((unitChar O E).semisimplifiedReduction _ (span_one_stable O E) s) :=
  nontrivial_semisimplifiedReduction _ _ _

end UnitLattice

end Representation.SemisimplifiedReductionSanity


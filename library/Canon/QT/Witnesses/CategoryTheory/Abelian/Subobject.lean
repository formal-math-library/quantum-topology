import Canon.CategoryTheory.Abelian.Subobject
import Canon.CategoryTheory.Abelian.Subobject.Sanity

namespace QT.Witnesses.CategoryTheory.Abelian.Subobject

open _root_.CategoryTheory _root_.CategoryTheory.Limits

/-- The `z`-axis `x = y = 0` in `ℚ³`. -/
def axisZ : Submodule ℚ (Fin 3 → ℚ) :=
  LinearMap.ker (LinearMap.pi fun i : Fin 2 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ)
    (Fin.castSucc i))

/-- The quotient object `ℚ³ → ℚ³ / ⟨e₂⟩` of `ℚ³` in `Vec_ℚ`: the quotient map by the `z`-axis, an
epimorphism onto a two-dimensional space (EGNO, Definition 1.3.5, the quotient `V → V/U` of a
vector space by a subspace). Catalogue: qt-def-quotient-object. -/
noncomputable def quotAxisZ : QuotientObject (ModuleCat.of ℚ (Fin 3 → ℚ)) where
  obj := ModuleCat.of ℚ ((Fin 3 → ℚ) ⧸ axisZ)
  π := ModuleCat.ofHom axisZ.mkQ
  epi := (ModuleCat.epi_iff_surjective _).mpr axisZ.mkQ_surjective

/-- `e₂ = (0, 0, 1)` lies on the `z`-axis. -/
theorem single_two_mem_axisZ : (Pi.single 2 1 : Fin 3 → ℚ) ∈ axisZ := by
  rw [axisZ, LinearMap.mem_ker]
  ext i
  fin_cases i <;> simp

/-- `e₀ = (1, 0, 0)` does not lie on the `z`-axis. -/
theorem single_zero_not_mem_axisZ : (Pi.single 0 1 : Fin 3 → ℚ) ∉ axisZ := by
  rw [axisZ, LinearMap.mem_ker]
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The projection of `quotAxisZ` is not zero: it does not kill `e₀ = (1, 0, 0)`. -/
theorem quotAxisZ_π_ne_zero : quotAxisZ.π ≠ 0 := by
  intro h
  have h1 : axisZ.mkQ (Pi.single 0 1) = 0 :=
    congrArg (fun f : ModuleCat.of ℚ (Fin 3 → ℚ) ⟶ _ => f.hom (Pi.single 0 1)) h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  exact single_zero_not_mem_axisZ h1

/-- The projection of `quotAxisZ` is not a monomorphism: it kills `e₂ = (0, 0, 1)`. -/
theorem quotAxisZ_π_not_mono : ¬ Mono quotAxisZ.π := by
  intro h
  have hi : Function.Injective axisZ.mkQ := (ModuleCat.mono_iff_injective _).mp h
  have h1 : axisZ.mkQ (Pi.single 2 1) = axisZ.mkQ 0 := by
    rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact single_two_mem_axisZ
  have h2 := congrFun (hi h1) 2
  simp at h2

end QT.Witnesses.CategoryTheory.Abelian.Subobject


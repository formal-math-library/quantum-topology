import Canon.TangleGeneral.Excision.Proofs.CutTrim
import Canon.TangleGeneral.Excision.Proofs.Pieces
import Canon.TangleGeneral.Excision.Proofs.Stage.LocallyIn

/-!
# The base of a tower of cuts: members small for a cover

In a cut model let properties of members be kept by new intervals, for instance to lie in one
member of an open cover.  The families all whose members have one of the properties form a
hereditary subdiagram, and so does the union over several properties.  The families which lie
near each parameter in a hereditary subdiagram form a hereditary one, the first member of a tower
of cutting stages: the subdiagram includes locally in it and membership is decided near each
parameter.

## Main definitions

* `TangleGeneral.Excision.CutModel.memberSub M P hP`: the families with all members in `P`.
* `TangleGeneral.Excision.CutModel.smallBase Y`: the families lying in `Y` near each parameter.

## Main results

* `TangleGeneral.Excision.CutModel.isHereditary_iUnion_memberSub`.
* `TangleGeneral.Excision.CutModel.isHereditary_smallBase`, `isLocal_le_smallBase`,
  `isLocalInParameter_smallBase`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} (M : CutModel n N) {i : ℕ}

/-- The families all whose members have a property which new intervals keep. -/
def memberSub (P : ∀ {K : Fin N → ℕ}, M.Member K → Prop)
    (hP : ∀ {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
      P μ → P (M.regrid lo hi μ)) : Sub M.diagram :=
  Sub.ofMem (fun v ↦ ∀ s, P (v.1 s)) (fun _ _ h _ ↦ h _) fun _ _ _ h _ ↦ hP _ _ _ (h _)

variable {M}

/-- The families all whose members have such a property form a hereditary subdiagram. -/
theorem isHereditary_memberSub {P : ∀ {K : Fin N → ℕ}, M.Member K → Prop}
    (hP : ∀ {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
      P μ → P (M.regrid lo hi μ)) : IsHereditary (M.memberSub P hP) i :=
  fun _ _ _ _ _ _ c hw hv s ↦ (hw.eq_regrid s).symm ▸ hP _ _ _ (hv (c s))

/-- A union of hereditary subdiagrams is hereditary. -/
theorem isHereditary_iUnion {ι : Sort*} {Y : ι → Sub M.diagram}
    (h : ∀ a, IsHereditary (Y a) i) : IsHereditary (Sub.iUnion Y) i :=
  fun _ _ _ _ v w c hw ⟨a, ha⟩ ↦ ⟨a, h a v w c hw ha⟩

/-- The families all whose members have one of several properties form a hereditary
subdiagram. -/
theorem isHereditary_iUnion_memberSub {ι : Sort*}
    {P : ι → ∀ {K : Fin N → ℕ}, M.Member K → Prop}
    (hP : ∀ a {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
      P a μ → P a (M.regrid lo hi μ)) :
    IsHereditary (Sub.iUnion fun a ↦ M.memberSub (P a) (hP a)) i :=
  isHereditary_iUnion fun a ↦ isHereditary_memberSub (hP a)

variable {Y : Sub M.diagram}

/-- A hereditary subdiagram contains the pullbacks of its families. -/
theorem IsHereditary.mem_pull (hY : IsHereditary Y i) {d : (Fin N → SimplexCategory)ᵒᵖ}
    {a b : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    {v : (M.diagram.obj d) _⦋b⦌} (h : Y.Mem v) :
    Y.Mem ((M.pullbacks fun j ↦ (d.unop j).len).pull u v) :=
  hY (L := op ⦋b⦌) (L' := op ⦋a⦌) v _ u (isPiece_pull i v u) h

variable (Y)

/-- The families which lie in `Y` near each parameter. -/
def smallBase : Sub M.diagram :=
  Local.locallyIn Y M.trimming.pullbacks M.trimming.map_pull

variable {Y}

/-- The families of a hereditary subdiagram lie in it near each parameter. -/
theorem le_smallBase (hY : IsHereditary Y i) : Y ≤ smallBase Y :=
  Local.le_locallyIn Y M.trimming.pullbacks M.trimming.map_pull fun u _ h ↦ hY.mem_pull u h

/-- **Small simplices.** A hereditary subdiagram includes locally in the families which lie in
it near each parameter. -/
theorem isLocal_le_smallBase (hY : IsHereditary Y i) :
    IsLocal (Sub.homOfLE (le_smallBase hY)) :=
  Local.isLocal_le_locallyIn Y M.trimming.pullbacks M.trimming.map_pull fun u _ h ↦ hY.mem_pull u h

/-- The families lying near each parameter in a hereditary subdiagram form a hereditary one. -/
theorem isHereditary_smallBase (hY : IsHereditary Y i) : IsHereditary (smallBase Y) i := by
  intro d d' L L' v w c hw hv
  obtain ⟨a, rfl⟩ : ∃ a, L = op ⦋a⦌ := ⟨L.unop.len, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, L' = op ⦋b⦌ := ⟨L'.unop.len, rfl⟩
  refine (Local.mem_locallyIn_iff Y M.trimming.pullbacks M.trimming.map_pull w).2 fun x ↦ ?_
  obtain ⟨O, hO, hx, hmem⟩ := (Local.mem_locallyIn_iff Y M.trimming.pullbacks
    M.trimming.map_pull v).1 hv (c x)
  refine ⟨c ⁻¹' O, hO.preimage c.continuous, hx, fun u hu ↦ ?_⟩
  refine hY _ _ _ (hw.pull u) (hmem (c.comp u) ?_)
  rintro _ ⟨y, rfl⟩
  exact hu ⟨y, rfl⟩

/-- Lying in `Y` near each parameter is decided near each parameter. -/
theorem isLocalInParameter_smallBase : M.trimming.IsLocalInParameter (smallBase Y) :=
  Local.isLocalInParameter_locallyIn Y M.trimming

end TangleGeneral.Excision.CutModel

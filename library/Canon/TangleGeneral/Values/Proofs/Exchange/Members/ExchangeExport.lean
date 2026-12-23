import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.HandleCounit
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.BirthCaps
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerCaps
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerPath

/-!
# The cap at the second handle in every solid

The rows before the two handles are births, so in every map to a solid with adjoints their values
are universal caps, and those at the first handle are a counit.  So the corner at the second
handle goes to a universal cap.  For the tangles read in their last three directions the solid is
that of the target.

## Main results

* `TangleGeneral.Values.IsSolid.mk_exchangeCorner_comp_mem_capClasses`: **the cap.**
* `TangleGeneral.Values.isPiece_firstHandle`: the pieces at the first handle.
* `TangleGeneral.Values.solidLevel_zero`, `solidLevel_succ`: the index of the solid.
* `TangleGeneral.Values.admitsAdjoints_solid_of_isTangleTarget`: its adjoints.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismGeneral.Generation CobordismGeneral.Exchange
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The solid of a target has adjoints from its codimension on. -/
theorem admitsAdjoints_solid_of_isTangleTarget {k j i : ℕ} {C : Local.Diagram (j + 3)}
    (hC : IsTangleTarget k C) (hi : 0 < i) (hi' : i < 3) (hk : k ≤ i + j) :
    AdmitsAdjoints i (solid j C) :=
  admitsAdjoints_solid j hi (hC.admitsAdjoints _ hk (by omega))

/-- Equal numbers of earlier directions give the same index. -/
theorem solidIndex_comap {a b : ℕ} (h : a = b) :
    solidIndex a ⋙ Pi.comap (fun _ ↦ SimplexCategory) (Fin.cast (show b + 3 = a + 3 by omega)) =
      solidIndex b := by
  subst h
  rfl

/-- The last three directions of tangles of dimension two are those of the solid. -/
theorem solidLevel_zero (j : ℕ) : solidLevel j 0 = solidIndex j :=
  solidIndex_comap (Nat.add_zero j)

/-- The last three directions of tangles of dimension three and more are those of the solid. -/
theorem solidLevel_succ (j n : ℕ) : solidLevel j (n + 1) = solidIndex (j + 1 + n) :=
  solidIndex_comap (a := j + (n + 1)) (b := j + 1 + n) (by omega)

variable {Z Z' : Local.Diagram 3} {τ : ModelTheory Z} (hτ : τ.AllowsSheared)
  {hε : |(1 : ℝ)| ≤ 1}

section Pieces

include hτ

/-- The first handle and its triangle over the rows cut in two are admissible. -/
theorem isPiece_firstHandle :
    (memberSheet τ 1 hε).IsPiece (between (m := 3) 0 2) (between (m := 3) 1 2) (𝟙 ⦋1⦌) ∧
      (cutSheet τ 1 hε).IsPiece (between (m := 3) 0 2)
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)) (vertexInto 1 0) :=
  ⟨Sheet.isPiece_of_comp _ (isPiece_memberSheet_middle_one hτ hε).1 (between (m := 2) 0 1)
      (𝟙 _) (𝟙 _) (by decide) (Category.id_comp _) (Category.id_comp _),
    isPiece_cut_one hτ (fun _ ↦ rfl) fun i ↦ by
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inr ⟨rfl, le_rfl⟩)]⟩

end Pieces

/-- **The corner at the second handle goes to a universal cap** in every solid with adjoints. -/
theorem IsSolid.mk_exchangeCorner_comp_mem_capClasses (hf : τ.AllowsFolds) (hZ : IsSolid Z')
    (hA₁ : AdmitsAdjoints 1 Z') (hA₂ : AdmitsAdjoints 2 Z') (φ : Z ⟶ Z') :
    SSet.π₀.mk (mapSpace.ofHom
        (exchangeCorner hτ ≫ Functor.whiskerLeft (consIndex (.mk 1) 2).op φ)) ∈
      capClasses hZ.isPlane_edgePlane := by
  have hτ' : (τ.comp φ).AllowsSheared := hτ
  have hf' : (τ.comp φ).AllowsFolds := hf
  have hr' : (τ.comp φ).AllowsRegular :=
    ModelTheory.AllowsMorse.allowsRegular hf'.allowsMorse
  have hε : |(1 : ℝ)| ≤ 1 := by simp
  have hε' : |(-1 : ℝ)| ≤ 1 := by simp
  obtain ⟨hb, hbt⟩ := isPiece_memberSheet_birth_one (hε := hε) hτ'
  obtain ⟨hb', hbt'⟩ := isPiece_memberSheet_birth_neg_one (hε' := hε') hτ'
  obtain ⟨hh₁, hht⟩ := isPiece_firstHandle (hε := hε) hτ'
  obtain ⟨q, hq, hqbox, hqtop⟩ := hZ.exists_birthCap_one hr' hA₁ hb hbt
  obtain ⟨q', hq', hqbox', hqtop'⟩ := hZ.exists_birthCap_neg_one hr' hA₁ hb' hbt'
  rw [exchangeCorner_comp hτ φ hτ']
  exact hZ.mk_mem_capClasses_exchangeCorner hτ' hε hε' hA₁ hA₂ hb hbt hq hqbox hqtop hb' hbt' hq'
    hqbox' hqtop' hh₁ hht (hZ.isCounitSquare_firstHandle hf' hA₂ hh₁ hht)

end TangleGeneral.Values

end

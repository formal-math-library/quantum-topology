/-
Evaluations of powers by simplices and families of one length.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Spine

/-!
# Constant families, values and markings of length one

Evaluation at the point followed by constant families over a simplex is restriction along the map
to the point. The value of a point family has the components of the family. A marking of a
coherent chain of length one is one pointing.

## Main results

* `BraidedDualizability.FFT.powerEval_comp_powerConst`
* `BraidedDualizability.FFT.valuePoint_components`
* `BraidedDualizability.FFT.ChainData.IsCoherent.exists_marking_pointing`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- Evaluation at the point followed by constant families is restriction to the point. -/
theorem powerEval_comp_powerConst (K : SSet.{u}) :
    powerEval Y pointVertexZero ≫ powerConst K Y =
      powerRestrict (SSet.stdSimplex.isTerminalObj₀.from K) Y := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  let Z := (Y.obj a).obj b
  have := isIso_constFamily_zero Z
  refine (cancel_epi (constFamily (Δ[0] : SSet.{u}) Z)).1 ?_
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (constFamily_evalAt pointVertexZero Z)).trans (Category.id_comp _))).trans
      (constFamily_pre _ Z).symm

section Values

variable {a : ℕ} (z : (Δ[0] : SSet.{u}) ⟶ (Y _⦋a⦌) _⦋0⦌)
  (q : Fin (a + 1) → ((Δ[0] : SSet.{u}) ⟶ (Y _⦋0⦌) _⦋0⦌))
  (γ : Fin (a + 1) → ((Δ[0] : SSet.{u}) ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)))
  (h₀ : ∀ v, z ≫ vertexMap Y v = γ v ≫ pathSpace.ev _ 0)
  (h₁ : ∀ v, q v = γ v ≫ pathSpace.ev _ 1)

/-- The paths of a value at a vertex. -/
theorem valuePaths_π (v : Fin (a + 1)) :
    valuePaths γ ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) = γ v := by
  refine (pathSpace.ofHom_map _ _).trans ?_
  rw [vertexPower.lift_π]
  exact ofHom_swapPath_evalPoint _

/-- **The components of the value of a point family.** -/
theorem valuePoint_components :
    SSet.const (valuePoint z q γ h₀ h₁) ≫ ((pinnedι Y).app (op ⦋a⦌)).app (op ⦋0⦌) = z ∧
      (∀ v, marksOf (valuePoint z q γ h₀ h₁) v = SSet.yonedaEquiv (q v)) ∧
      ∀ v, SSet.const (valuePoint z q γ h₀ h₁) ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) = γ v := by
  have h : ∀ {Z : SSet.{u}} (f : (((pinned Y) _⦋a⦌) _⦋0⦌) ⟶ Z) (x : Δ[0] ⟶ _),
      (SSet.const (SSet.yonedaEquiv x) : Δ[0] ⟶ ((pinned Y) _⦋a⦌) _⦋0⦌) ≫ f = x ≫ f :=
    fun f x => congrArg (· ≫ f) (eq_const_yonedaEquiv x).symm
  refine ⟨(h _ _).trans (hoPullback.mk_fst _ _ _ _ _), fun v => ?_, fun v => ?_⟩
  · change (vertexPower.π (op ⦋a⦌) (discrete.obj (levelPoint Y 0)) v).app (op ⦋0⦌)
      ((hoPullback.snd (((vertexLeg Y).app (op ⦋a⦌)).app (op ⦋0⦌))
        (((markLeg Y).app (op ⦋a⦌)).app (op ⦋0⦌))).app (op ⦋0⦌) _) = _
    refine (congrArg ((vertexPower.π (op ⦋a⦌) _ v).app (op ⦋0⦌))
      ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)))).trans ?_
    let g : Fin (a + 1) → (discrete.obj (levelPoint Y 0)) _⦋0⦌ :=
      fun w ↦ SSet.yonedaEquiv (X := (Y _⦋0⦌) _⦋0⦌) (q w)
    exact π_app_yonedaEquiv_lift_const (op ⦋a⦌) g v
  · refine (h (pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v))
      (hoPullback.mk z (valueMarks q) (valuePaths γ) (valuePoint_zero z γ h₀)
        (valuePoint_one q γ h₁))).trans ?_
    refine (hoPullback.mk_path_assoc z (valueMarks q) (valuePaths γ) (valuePoint_zero z γ h₀)
      (valuePoint_one q γ h₁) _).trans ?_
    exact valuePaths_π γ v

end Values

namespace ChainData.IsCoherent

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {C : ChainData h 1}

/-- **A pointing of the edge of a coherent chain of length one is a marking.** -/
theorem exists_marking_pointing (hC : C.IsCoherent)
    (π : Pointing (C.point 0) (C.point 1) (C.arr 0 1 (Fin.zero_le _))) :
    ∃ y : C.Marking, y.pointing 0 1 (Fin.zero_le _) = π := by
  let P : ∀ i j (hij : i ≤ j), Pointing (C.point i) (C.point j) (C.arr i j hij) := fun i j =>
    match i, j with
    | 0, 0 => fun _ => moveTo (idPointing (C.point 0)) (C.unit 0).hom
    | 0, 1 => fun _ => π
    | 1, 0 => fun e => absurd e (by decide)
    | 1, 1 => fun _ => moveTo (idPointing (C.point 1)) (C.unit 1).hom
  have hid : ∀ i, P i i le_rfl = moveTo (idPointing (C.point i)) (C.unit i).hom :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  refine ⟨⟨P, hid, fun i j l hij hjl => ?_⟩, rfl⟩
  by_cases e : i = j
  · subst e
    rw [hid]
    exact (hC.compPointing_unit_left (i := i) (l := l) (hil := hjl) (P i l hjl)).symm
  · have third : ∀ {a b c : Fin 2}, a ≤ b → ¬a = b → b ≤ c → b = c := by decide
    obtain rfl : j = l := third hij e hjl
    rw [hid]
    exact (hC.compPointing_unit_right (i := i) (l := j) (hil := hij) (P i j hij)).symm

end ChainData.IsCoherent

end BraidedDualizability.FFT

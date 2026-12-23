import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Winding
import Canon.Other.Proofs.Lemmas.Skein.WindingGrading
import Mathlib.Data.ZMod.Basic

/-!
# The classes of band counts and the winding automorphisms

A chord diagram in a band graph is an eigenvector of the automorphism of the winding of every map
to the circle. Its sign is a character of the numbers of strands in the bands modulo two. We only
take maps that are one outside a compact set: for a surface punctured at finitely many points
these characters are the parities of the intersection numbers with the closed curves.
-/

noncomputable section

open Function Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

/-- A product over ports of a sign for the strands counts the strands of each band. -/
theorem prod_strands_eq_negOnePow {β : Type*} [Fintype β] [DecidableEq β] (w : β → ℤ)
    (m : List (Port β)) :
    (m.map fun u => if u.2 then 1 else (w u.1.1).negOnePow).prod =
      (∑ b, (m.countP fun u => side u = (b, false) : ℤ) * w b).negOnePow := by
  induction m with
  | nil => simp
  | cons u m ih =>
    obtain ⟨⟨b, i⟩, c⟩ := u
    rw [List.map_cons, List.prod_cons, ih]
    cases c
    · simp only [Bool.false_eq_true, if_false, ← Int.negOnePow_add]
      congr 1
      simp [List.countP_cons, side, add_mul, Finset.sum_add_distrib, add_comm]
    · simp [side]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {G : BandData F}

open BandData

/-- The differentiable maps to the circle that are one outside a compact set. -/
abbrev CompactCircleMap (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] : Type _ :=
  {p : F → Circle // MDifferentiable I 𝓘(ℝ, ℂ) (fun x => (p x : ℂ)) ∧ HasCompactMulSupport p}

/-- For each map to the circle a character of the band counts modulo two gives the winding signs
of laid out chord diagrams. -/
theorem IsBandGraph.exists_windingCharacter (hG : IsBandGraph o G) :
    ∃ W : (Fin G.numEdges → ZMod 2) →+
        (CompactCircleMap I F → ZMod 2),
      ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
        ∀ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.support = G.supportSet I Λ l →
          L.windingSign (fun x => p.1 x.1) = (-1) ^
            (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val := by
  have hw := fun p : CompactCircleMap I F =>
    hG.exists_windingSign (q := p.1)
      (Topology.IsInducing.subtypeVal.continuous_iff.2 p.2.1.continuous)
  choose w hw using hw
  refine ⟨{ toFun := fun c p => ∑ e, c e * (w p e : ZMod 2)
            map_zero' := funext fun p => by simp
            map_add' := fun c d => funext fun p => by simp [add_mul, Finset.sum_add_distrib] },
    fun p l hl Λ hΛ L hL => ?_⟩
  rw [hw p l hl Λ hΛ L hL, prod_strands_eq_negOnePow]
  set z := ∑ e, (((ends l).countP fun u => side u = (e, false) : ℕ) : ℤ) * w p e with hz
  have hcast : (z : ZMod 2) =
      ∑ e, (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2) * (w p e : ZMod 2) := by
    simp [hz]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← hcast]
  rcases Int.even_or_odd z with h | h
  · rw [Int.negOnePow_even z h, (ZMod.intCast_eq_zero_iff_even (n := z)).2 h]
    simp
  · rw [Int.negOnePow_odd z h, (ZMod.intCast_eq_one_iff_odd (n := z)).2 h]
    simp [ZMod.val_one]

/-- A winding character gives the signs by which the winding automorphism multiplies chord
diagrams, at every parameter. -/
theorem IsBandGraph.windingEquiv_diagramSkein (hG : IsBandGraph o G) (R : Type*) [CommRing R]
    (A : Rˣ)
    {W : (Fin G.numEdges → ZMod 2) →+
      (CompactCircleMap I F → ZMod 2)}
    (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.support = G.supportSet I Λ l →
        L.windingSign (fun x => p.1 x.1) = (-1) ^
          (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val)
    (p : CompactCircleMap I F)
    {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} (hl : IsState G.sideDisc l) :
    SkeinAlgebra.windingEquiv p.2.1 o R A (diagramSkein o R A G l) =
      (-1 : R) ^ (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val
          •
        diagramSkein o R A G l := by
  have hr := hG.isAdmissible_rankLayout hl
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hr
  rw [diagramSkein_eq o R A hG hl hr hL, SkeinAlgebra.windingEquiv_mk, hW p l hl _ hr L hL]
  simp

end Canon.Skein.BandModel

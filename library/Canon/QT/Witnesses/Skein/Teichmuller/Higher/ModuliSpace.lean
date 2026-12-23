import Canon.Skein.Teichmuller.Higher.ModuliSpace
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup


noncomputable section

open Matrix TrivalentRibbonGraph

namespace QT.Witnesses.Skein.Teichmuller.Higher.ModuliSpace


abbrev SL2 : Type := SpecialLinearGroup (Fin 2) ℚ

theorem inv_apply_one_zero (g : SL2) :
    ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = -(g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 := by
  simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]

def borel : Subgroup SL2 where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change (a : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 at ha
    change (b : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 at hb
    change ((a * b : SL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0
    rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, ha, hb]
    ring
  one_mem' := by simp
  inv_mem' {g} h := by
    change (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 at h
    change ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0
    rw [inv_apply_one_zero, h, neg_zero]

theorem mem_borel_iff (g : SL2) : g ∈ borel ↔ (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
  Iff.rfl

def wElt : SL2 := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

def diagElt (q : ℚ) (hq : q ≠ 0) : SL2 := ⟨!![q, 0; 0, q⁻¹], by simp [det_fin_two, hq]⟩

def dElt : SL2 := diagElt 2 two_ne_zero

def eElt : SL2 := diagElt 3 three_ne_zero

theorem smul_mk_eq {g x y : SL2} (h : (g * x)⁻¹ * y ∈ borel) :
    g • (x : SL2 ⧸ borel) = (y : SL2 ⧸ borel) := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  exact h

@[simp] theorem coe_wElt : (wElt : Matrix (Fin 2) (Fin 2) ℚ) = !![0, -1; 1, 0] := rfl

@[simp] theorem coe_diagElt (q : ℚ) (hq : q ≠ 0) :
    (diagElt q hq : Matrix (Fin 2) (Fin 2) ℚ) = !![q, 0; 0, q⁻¹] := rfl

theorem coe_inv' (g : SL2) :
    ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℚ) = adjugate (g : Matrix (Fin 2) (Fin 2) ℚ) :=
  SpecialLinearGroup.coe_inv g

theorem diagElt_mem_borel (q : ℚ) (hq : q ≠ 0) : diagElt q hq ∈ borel := by
  rw [mem_borel_iff, coe_diagElt]; rfl

theorem wElt_conj_diagElt_mem_borel (q : ℚ) (hq : q ≠ 0) :
    (diagElt q hq * wElt)⁻¹ * wElt ∈ borel := by
  rw [mem_borel_iff]
  simp only [SpecialLinearGroup.coe_mul, coe_inv', coe_wElt, coe_diagElt, adjugate_fin_two,
    mul_fin_two]
  simp

theorem wElt_conj_diagElt_inv_mem_borel (q : ℚ) (hq : q ≠ 0) :
    ((diagElt q hq)⁻¹ * wElt)⁻¹ * wElt ∈ borel := by
  rw [mem_borel_iff]
  simp only [SpecialLinearGroup.coe_mul, coe_inv', coe_wElt, coe_diagElt, adjugate_fin_two,
    mul_fin_two]
  simp

theorem mk_wElt_ne_mk_one : (wElt : SL2 ⧸ borel) ≠ ((1 : SL2) : SL2 ⧸ borel) := by
  rw [Ne, QuotientGroup.eq, mem_borel_iff]
  simp only [mul_one, coe_inv', coe_wElt, adjugate_fin_two]
  simp


def thetaPair (p : Fin 2 × Fin 3) : Fin 2 × Fin 3 := (p.1 + 1, p.2)

def theta : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair := thetaPair
  pair_involutive := by unfold Function.Involutive thetaPair; decide

def edgeTransport : Fin 3 → SL2 := ![wElt, dElt, eElt]

def thetaTransport (h : Fin 2 × Fin 3) : SL2 :=
  if h.1 = 0 then edgeTransport h.2 else (edgeTransport h.2)⁻¹

def thetaConnection : Connection SL2 theta 1 where
  transport := thetaTransport
  transport_pair := by
    change ∀ h : Fin 2 × Fin 3, thetaPair h ≠ h →
      thetaTransport (thetaPair h) * thetaTransport h = 1
    rintro ⟨v, i⟩ -
    fin_cases v <;> simp [thetaPair, thetaTransport]
  transport_leg := by
    change ∀ h : Fin 2 × Fin 3, thetaPair h = h → _
    rintro ⟨v, i⟩ hh
    fin_cases v <;> simp [thetaPair] at hh

abbrev flagOne : SL2 ⧸ borel := ((1 : SL2) : SL2 ⧸ borel)

abbrev flagW : SL2 ⧸ borel := (wElt : SL2 ⧸ borel)

def thetaFlag (c : Fin 2 × Fin 3) : SL2 ⧸ borel :=
  ![![flagOne, flagW, flagOne], ![flagW, flagOne, flagW]] c.1 c.2

theorem thetaFlag_flat (c : Fin 2 × Fin 3) :
    thetaFlag (thetaPair (c.1, c.2 + 1)) = thetaTransport (c.1, c.2 + 1) • thetaFlag c := by
  obtain ⟨v, i⟩ := c
  fin_cases v <;> fin_cases i <;>
    simp only [thetaPair, thetaTransport, thetaFlag, edgeTransport, dElt, eElt] <;> symm
  · exact smul_mk_eq (by simpa using diagElt_mem_borel 2 two_ne_zero)
  · exact smul_mk_eq (by simpa using wElt_conj_diagElt_mem_borel 3 three_ne_zero)
  · exact smul_mk_eq (by simp)
  · exact smul_mk_eq (by simpa using wElt_conj_diagElt_inv_mem_borel 2 two_ne_zero)
  · exact smul_mk_eq (by simpa using borel.inv_mem (diagElt_mem_borel 3 three_ne_zero))
  · exact smul_mk_eq (by simp)

def thetaFramed : FlaggedLocalSystem SL2 theta borel 1 where
  conn := thetaConnection
  flag := thetaFlag
  flag_flat c _ := thetaFlag_flat c


def thetaCoverPair (p : (Fin 2 × Fin 2) × Fin 3) : (Fin 2 × Fin 2) × Fin 3 :=
  ((p.1.1 + 1, p.1.2 + if p.2 = 0 then 1 else 0), p.2)

def thetaCover : TrivalentRibbonGraph where
  Vertex := Fin 2 × Fin 2
  pair := thetaCoverPair
  pair_involutive := by unfold Function.Involutive thetaCoverPair; decide

def thetaCoverProj : Hom thetaCover theta where
  toFun := (fun h => (h.1.1, h.2) : (Fin 2 × Fin 2) × Fin 3 → Fin 2 × Fin 3)
  map_add_one _ := rfl
  map_pair := by
    change ∀ h : (Fin 2 × Fin 2) × Fin 3,
      ((thetaCoverPair h).1.1, (thetaCoverPair h).2) = thetaPair (h.1.1, h.2)
    unfold thetaPair thetaCoverPair; decide
  map_inner := by
    change ∀ h : (Fin 2 × Fin 2) × Fin 3, thetaCoverPair h ≠ h →
      thetaPair (h.1.1, h.2) ≠ (h.1.1, h.2)
    unfold thetaPair thetaCoverPair; decide

def sheetSwap (v : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (v.1, v.2 + 1)

def thetaCoverDeck : Hom thetaCover thetaCover where
  toFun := (fun h => (sheetSwap h.1, h.2) :
    (Fin 2 × Fin 2) × Fin 3 → (Fin 2 × Fin 2) × Fin 3)
  map_add_one _ := rfl
  map_pair := by
    change ∀ h : (Fin 2 × Fin 2) × Fin 3,
      (sheetSwap (thetaCoverPair h).1, (thetaCoverPair h).2) =
        thetaCoverPair (sheetSwap h.1, h.2)
    unfold sheetSwap thetaCoverPair; decide
  map_inner := by
    change ∀ h : (Fin 2 × Fin 2) × Fin 3, thetaCoverPair h ≠ h →
      thetaCoverPair (sheetSwap h.1, h.2) ≠ (sheetSwap h.1, h.2)
    unfold sheetSwap thetaCoverPair; decide

theorem thetaCover_pair_sheet : thetaCover.pair ((0, 0), 0) = ((1, 1), 0) := rfl


def monogonPair (h : Unit × Fin 3) : Unit × Fin 3 := (h.1, ![1, 0, 2] h.2)

def monogon : TrivalentRibbonGraph where
  Vertex := Unit
  pair := monogonPair
  pair_involutive := by unfold Function.Involutive monogonPair; decide

def monogonCoverPair (h : Fin 2 × Fin 3) : Fin 2 × Fin 3 :=
  (if h.2 = 2 then h.1 else h.1 + 1, ![1, 0, 2] h.2)

def monogonCover : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair := monogonCoverPair
  pair_involutive := by unfold Function.Involutive monogonCoverPair; decide

theorem monogon_minimalPeriod : Function.minimalPeriod monogon.faceSucc ((), 0) = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
    (show Function.IsFixedPt monogon.faceSucc ((), 0) from rfl)

theorem monogonCover_minimalPeriod (v : Fin 2) :
    Function.minimalPeriod monogonCover.faceSucc (v, 0) = 2 :=
  Function.minimalPeriod_eq_prime (p := 2) (by fin_cases v <;> rfl)
    (by fin_cases v <;> unfold monogonCover monogonCoverPair <;> decide)

def monogonCoverProj : Hom monogonCover monogon where
  toFun := (fun h => ((), h.2) : Fin 2 × Fin 3 → Unit × Fin 3)
  map_add_one _ := rfl
  map_pair _ := rfl
  map_inner := by
    change ∀ h : Fin 2 × Fin 3, monogonCoverPair h ≠ h →
      monogonPair ((), h.2) ≠ ((), h.2)
    unfold monogonCoverPair monogonPair; decide

def monogonCoverDeck : Hom monogonCover monogonCover where
  toFun := (fun h => (h.1 + 1, h.2) : Fin 2 × Fin 3 → Fin 2 × Fin 3)
  map_add_one _ := rfl
  map_pair := by
    change ∀ h : Fin 2 × Fin 3, ((monogonCoverPair h).1 + 1, (monogonCoverPair h).2) =
      monogonCoverPair (h.1 + 1, h.2)
    unfold monogonCoverPair; decide
  map_inner := by
    change ∀ h : Fin 2 × Fin 3, monogonCoverPair h ≠ h →
      monogonCoverPair (h.1 + 1, h.2) ≠ (h.1 + 1, h.2)
    unfold monogonCoverPair; decide

instance : DecidableEq monogon.Vertex := (inferInstance : DecidableEq Unit)

instance : DecidableEq monogonCover.Vertex := (inferInstance : DecidableEq (Fin 2))

instance : Fintype monogonCover.Vertex := (inferInstance : Fintype (Fin 2))

set_option maxRecDepth 4000 in
def monogonDoubleCover : DoubleCover monogon where
  cover := monogonCover
  proj := monogonCoverProj
  deck := monogonCoverDeck
  deck_ne := by decide
  proj_deck := by intros; rfl
  fibre := by decide
  proj_surjective := by
    first
      | exact fun h => ⟨((0 : Fin 2), h.2), rfl⟩
      | exact fun _ => ⟨(0 : Fin 2), rfl⟩
  branch := ((), 0)
  branch_puncture m := by
    rw [Function.iterate_fixed (rfl : monogon.faceSucc ((), 0) = ((), 0))]
    change monogonPair ((), 1) ≠ ((), 1)
    unfold monogonPair; decide
  ramified := by
    rintro ⟨v, i⟩ hp
    have hi := congrArg Prod.snd hp
    change i = 0 at hi
    subst hi
    first
      | exact (monogonCover_minimalPeriod v).trans
          (congrArg (fun n => 2 * n) monogon_minimalPeriod).symm
      | (rw [monogon_minimalPeriod]; exact monogonCover_minimalPeriod v)
  unramified := by
    rintro ⟨⟨⟩, i⟩ c h₁ _ hne _
    have hc := h₁.1
    clear h₁
    fin_cases i
    exacts [(hne 0 rfl).elim, (hc 0 rfl).elim, (hc 1 rfl).elim]

end QT.Witnesses.Skein.Teichmuller.Higher.ModuliSpace

import Canon.AlgebraicTopology.InstantonFloer.ChainComplex
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Connected.PathConnected

namespace QT.Witnesses.AlgebraicTopology.InstantonFloer.ChainComplex

open _root_.InstantonFloer

abbrev heartΛ : Fin 4 → Type := fun _ => ℤˣ

def heartSrc : Fin 4 → Fin 4 := ![0, 1, 2, 2]

def heartTgt : Fin 4 → Fin 4 := ![2, 2, 3, 3]

def heartE : Fin 4 → (ℤˣ ≃ ℤˣ) := ![Equiv.refl ℤˣ, Equiv.refl ℤˣ, Equiv.refl ℤˣ, Equiv.neg ℤˣ]

theorem heartE_neg (m : Fin 4) (o : ℤˣ) : heartE m (-o) = -heartE m o := by
  fin_cases m <;> rfl

def heartι : Fin 4 → ℝ × ℝ := ![(2, 0), (2, 1), (1, 0), (0, 0)]

noncomputable def heartGr (x y : ℝ × ℝ) (_ : Path.Homotopic.Quotient x y) : ℤ :=
  ⌊x.1⌋ - ⌊y.1⌋

def heartSwap : Equiv.Perm (Fin 4) := Equiv.swap 2 3

theorem heartSwap_composable :
    ∀ a b : Fin 4, heartTgt a = heartSrc b → heartTgt a = heartSrc (heartSwap b) := by decide

theorem heartSwap_ne : ∀ a b : Fin 4, heartTgt a = heartSrc b → heartSwap b ≠ b := by decide

theorem heartTgt_swap : ∀ b : Fin 4, heartTgt (heartSwap b) = heartTgt b := by decide

theorem trajectoryMap_neg_refl :
    trajectoryMap (Λ := heartΛ) (β₁ := 2) (β₀ := 3) (Equiv.neg ℤˣ) (fun _ => rfl) =
      -trajectoryMap (Λ := heartΛ) (β₁ := 2) (β₀ := 3) (Equiv.refl ℤˣ) (fun _ => rfl) := by
  apply DirectSum.addHom_ext'
  intro i
  apply AddMonoidHom.ext
  intro f
  simp only [trajectoryMap, AddMonoidHom.comp_apply, AddMonoidHom.neg_apply,
    AddEquiv.coe_toAddMonoidHom]
  rw [← map_neg]
  congr 1
  apply Subtype.ext
  funext o
  exact (DFinsupp.evalAddMonoidHom 2
    (DirectSum.of (fun β => ↥(oddFunctions (heartΛ β))) i f) :
      ↥(oddFunctions ℤˣ)).2 o

theorem heart_sign (i : Fin 4) :
    (trajectoryMap (Λ := heartΛ) (β₁ := 2) (β₀ := 3) (Equiv.neg ℤˣ) (fun _ => rfl)).comp
        (trajectoryMap (Λ := heartΛ) (β₁ := i) (β₀ := 2) (Equiv.refl ℤˣ) (fun _ => rfl)) =
      -(trajectoryMap (Λ := heartΛ) (β₁ := 2) (β₀ := 3) (Equiv.refl ℤˣ) (fun _ => rfl)).comp
        (trajectoryMap (Λ := heartΛ) (β₁ := i) (β₀ := 2) (Equiv.refl ℤˣ) (fun _ => rfl)) := by
  rw [trajectoryMap_neg_refl, AddMonoidHom.neg_comp]

theorem heart_sign' (i : Fin 4) :
    (trajectoryMap (Λ := heartΛ) (β₁ := 2) (β₀ := 3) (Equiv.refl ℤˣ) (fun _ => rfl)).comp
        (trajectoryMap (Λ := heartΛ) (β₁ := i) (β₀ := 2) (Equiv.refl ℤˣ) (fun _ => rfl)) =
      -(trajectoryMap (Λ := heartΛ) (β₁ := 2) (β₀ := 3) (Equiv.neg ℤˣ) (fun _ => rfl)).comp
        (trajectoryMap (Λ := heartΛ) (β₁ := i) (β₀ := 2) (Equiv.refl ℤˣ) (fun _ => rfl)) := by
  rw [heart_sign, neg_neg]

noncomputable def heartData : FloerData heartΛ (Fin 4) (ℝ × ℝ) where
  src := heartSrc
  tgt := heartTgt
  e m := heartE m
  he m o := heartE_neg m o
  card_orientation _ := Nat.card_eq_fintype_card.trans Fintype.card_units_int
  neg_ne _ o := neg_units_ne_self o
  ι := heartι
  gr := heartGr
  z m := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  gr_z m := by fin_cases m <;> simp [heartGr, heartι, heartSrc, heartTgt, Matrix.cons_val]
  pairing p := ⟨(p.1.1, heartSwap p.1.2), heartSwap_composable _ _ p.2⟩
  pairing_involutive p := Subtype.ext (Prod.ext rfl (Equiv.swap_apply_self _ _ _))
  pairing_ne p h := heartSwap_ne _ _ p.2 (congrArg (fun q => q.1.2) h)
  src_pairing _ := rfl
  tgt_pairing p := heartTgt_swap _
  trajectoryMap_pairing p := by
    obtain ⟨⟨a, b⟩, h⟩ := p
    fin_cases a <;> fin_cases b <;> first
      | exact absurd h (by decide)
      | exact heart_sign 0 | exact heart_sign 1 | exact heart_sign' 0 | exact heart_sign' 1

theorem heartData_differential_max (g : oddFunctions ℤˣ) :
    floerDifferential heartData (DirectSum.of (fun β => ↥(oddFunctions (heartΛ β))) 0 g) =
      DirectSum.of (fun β => ↥(oddFunctions (heartΛ β))) 2 g := by
  have h : ∀ j, DFinsupp.evalAddMonoidHom j
      (DirectSum.of (fun β => ↥(oddFunctions (heartΛ β))) 0 g) =
        DirectSum.of (fun β => ↥(oddFunctions (heartΛ β))) 0 g j := fun _ => rfl
  simp only [floerDifferential, Fin.sum_univ_four, trajectoryMap]
  simp [heartData, heartSrc, heartTgt, heartE, oddFunctions.map, Matrix.cons_val, h,
    DirectSum.of_eq_of_ne]
  exact map_zero _

end QT.Witnesses.AlgebraicTopology.InstantonFloer.ChainComplex

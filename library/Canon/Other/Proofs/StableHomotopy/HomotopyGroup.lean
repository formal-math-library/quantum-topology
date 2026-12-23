import Canon.Other.Proofs.Lemmas.StableHomotopy.CommonStage
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The stable homotopy groups of a spectrum

Two classes are added by concatenating loops that represent them at one stage. This makes stable
homotopy in each degree an abelian group, the colimit of the homotopy groups of the spaces, and a
functor on spectra.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum} {k : ℤ}

/-- Any two classes have loops at one stage of positive dimension. -/
theorem exists_concatenation (a b : E.StableHomotopyGroup k) :
    ∃ (c : E.StableHomotopyGroup k) (n m : ℕ) (h : ((m + 1 : ℕ) : ℤ) = n + k)
      (f g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)),
      StableHomotopyGroup.mk ⟨n, m + 1, h, f⟩ = a ∧ StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩ = b ∧
        StableHomotopyGroup.mk ⟨n, m + 1, h, GenLoop.transAt 0 f g⟩ = c := by
  obtain ⟨N₁, h₁⟩ := exists_rep_at a
  obtain ⟨N₂, h₂⟩ := exists_rep_at b
  let N := N₁ + N₂ + (1 - k).toNat
  have h : ((((N : ℤ) + k - 1).toNat + 1 : ℕ) : ℤ) = N + k := by omega
  obtain ⟨f, hf⟩ := h₁ N _ h (by omega)
  obtain ⟨g, hg⟩ := h₂ N _ h (by omega)
  exact ⟨_, N, _, h, f, g, hf, hg, rfl⟩

/-- The sum of two classes: concatenation of representatives at one stage. -/
instance : Add (E.StableHomotopyGroup k) :=
  ⟨fun a b => (exists_concatenation a b).choose⟩

/-- The zero class: the constant loops. -/
instance : Zero (E.StableHomotopyGroup k) :=
  ⟨StableHomotopyGroup.mk ⟨(-k).toNat, k.toNat, by omega, GenLoop.const⟩⟩

/-- The sum of the classes of two loops of one stage is the class of their concatenation. -/
theorem mk_add_mk {n m : ℕ} (h : ((m + 1 : ℕ) : ℤ) = n + k)
    (f g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)) :
    StableHomotopyGroup.mk ⟨n, m + 1, h, f⟩ + StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩ =
      StableHomotopyGroup.mk ⟨n, m + 1, h, GenLoop.transAt 0 f g⟩ := by
  obtain ⟨n', m', h', f', g', hf, hg, hc⟩ := (exists_concatenation
    (StableHomotopyGroup.mk (⟨n, m + 1, h, f⟩ : E.Representative k))
    (StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩)).choose_spec
  exact hc.symm.trans (mk_transAt_congr hf hg)

/-- The class of a homotopy class of loops of one stage. -/
def stageClass {n m : ℕ} (h : (m : ℤ) = n + k) :
    HomotopyGroup.Pi m (E.space n) (E.base n) → E.StableHomotopyGroup k :=
  Quotient.lift (fun f => StableHomotopyGroup.mk ⟨n, m, h, f⟩)
    fun _ _ H => Quot.sound (Step.homotopic h H)

/-- Every class is the class of a homotopy class at every late stage. -/
theorem exists_stageClass_eq (c : E.StableHomotopyGroup k) :
    ∃ N₀, ∀ N m : ℕ, ∀ h : (m : ℤ) = N + k, N₀ ≤ N → ∃ x, stageClass h x = c := by
  obtain ⟨N₀, hN⟩ := exists_rep_at c
  exact ⟨N₀, fun N m h hle => (hN N m h hle).elim fun f hf => ⟨⟦f⟧, hf⟩⟩

/-- The class of a product in the homotopy group of a stage is the sum of the classes. -/
theorem stageClass_mul {n m : ℕ} (h : ((m + 2 : ℕ) : ℤ) = n + k)
    (x y : HomotopyGroup.Pi (m + 2) (E.space n) (E.base n)) :
    stageClass h (x * y) = stageClass h x + stageClass h y := by
  induction x using Quotient.inductionOn with
  | _ f =>
    induction y using Quotient.inductionOn with
    | _ g =>
      have e : ((· * ·) : _ → _ → HomotopyGroup.Pi (m + 2) (E.space n) (E.base n)) ⟦f⟧ ⟦g⟧ =
          ⟦GenLoop.transAt 0 f g⟧ := (mul_comm _ _).trans HomotopyGroup.mul_spec
      exact (congrArg (stageClass h) e).trans (mk_add_mk h f g).symm

/-- The class of the unit of a stage is zero. -/
theorem stageClass_one {n m : ℕ} (h : ((m + 2 : ℕ) : ℤ) = n + k) :
    stageClass h (1 : HomotopyGroup.Pi (m + 2) (E.space n) (E.base n)) =
      (0 : E.StableHomotopyGroup k) :=
  mk_const_eq h _

/-- Any three classes come from one stage of dimension at least two. -/
theorem exists_stage (a b c : E.StableHomotopyGroup k) :
    ∃ (n m : ℕ) (h : ((m + 2 : ℕ) : ℤ) = n + k)
      (x y z : HomotopyGroup.Pi (m + 2) (E.space n) (E.base n)),
      stageClass h x = a ∧ stageClass h y = b ∧ stageClass h z = c := by
  obtain ⟨N₁, h₁⟩ := exists_stageClass_eq a
  obtain ⟨N₂, h₂⟩ := exists_stageClass_eq b
  obtain ⟨N₃, h₃⟩ := exists_stageClass_eq c
  let N := N₁ + N₂ + N₃ + (2 - k).toNat
  have h : ((((N : ℤ) + k - 2).toNat + 2 : ℕ) : ℤ) = N + k := by omega
  obtain ⟨x, hx⟩ := h₁ N _ h (by omega)
  obtain ⟨y, hy⟩ := h₂ N _ h (by omega)
  obtain ⟨z, hz⟩ := h₃ N _ h (by omega)
  exact ⟨N, _, h, x, y, z, hx, hy, hz⟩

/-- Every class has an inverse. -/
theorem exists_add_eq_zero (a : E.StableHomotopyGroup k) : ∃ b, b + a = 0 := by
  obtain ⟨n, m, h, x, -, -, rfl, -, -⟩ := exists_stage a a a
  exact ⟨stageClass h x⁻¹, by rw [← stageClass_mul, inv_mul_cancel, stageClass_one]⟩

/-- The inverse of a class. -/
instance : Neg (E.StableHomotopyGroup k) := ⟨fun a => (exists_add_eq_zero a).choose⟩

/-- Stable homotopy in each degree is an abelian group. -/
instance : AddCommGroup (E.StableHomotopyGroup k) where
  add_assoc a b c := by
    obtain ⟨n, m, h, x, y, z, rfl, rfl, rfl⟩ := exists_stage a b c
    rw [← stageClass_mul, ← stageClass_mul, ← stageClass_mul, ← stageClass_mul, mul_assoc]
  zero_add a := by
    obtain ⟨n, m, h, x, -, -, rfl, -, -⟩ := exists_stage a a a
    rw [← stageClass_one h, ← stageClass_mul, one_mul]
  add_zero a := by
    obtain ⟨n, m, h, x, -, -, rfl, -, -⟩ := exists_stage a a a
    rw [← stageClass_one h, ← stageClass_mul, mul_one]
  add_comm a b := by
    obtain ⟨n, m, h, x, y, -, rfl, rfl, -⟩ := exists_stage a b a
    rw [← stageClass_mul, ← stageClass_mul, mul_comm]
  neg_add_cancel a := (exists_add_eq_zero a).choose_spec
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The maps induced on stable homotopy by maps of spectra are additive. -/
theorem stableHomotopyMap_add (φ : E ⟶ F) (a b : E.StableHomotopyGroup k) :
    stableHomotopyMap φ k (a + b) = stableHomotopyMap φ k a + stableHomotopyMap φ k b := by
  obtain ⟨c, n, m, h, f, g, rfl, rfl, -⟩ := exists_concatenation a b
  rw [mk_add_mk]
  refine Eq.trans ?_ (mk_add_mk h (mapLoop φ f) (mapLoop φ g)).symm
  refine congrArg (fun l => StableHomotopyGroup.mk (⟨n, m + 1, h, l⟩ : F.Representative k))
    (GenLoop.ext _ _ fun y => ?_)
  exact apply_ite (φ.app n) _ _ _

/-- The stable homotopy groups: in degree `k` the abelian group of classes of `(n + k)`-loops in
the spaces `n`, added by concatenation at a common stage, as a functor on spectra.

-/
def homotopyGroupFunctor (k : ℤ) : Spectrum ⥤ AddCommGrpCat where
  obj E := AddCommGrpCat.of (E.StableHomotopyGroup k)
  map φ := AddCommGrpCat.ofHom (AddMonoidHom.mk' (stableHomotopyMap φ k) (stableHomotopyMap_add φ))
  map_id E := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
    congrFun (stableHomotopyMap_id E k) a)
  map_comp φ ψ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
    congrFun (stableHomotopyMap_comp φ ψ k) a)

end Spectrum

end StableHomotopy

end Canon

end

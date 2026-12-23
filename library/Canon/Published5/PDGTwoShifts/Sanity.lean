/-
Tests for the composition of two grading shifts of p-DG modules.
-/
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Published5.PDGTwoShifts

/-!
# Tests for the composition of two grading shifts

The isomorphism is the identity on elements and is compatible with three shifts, the grading moves
up by the sum, the shifts are equivalences, and for the point over a nontrivial ring two shifts make
no other shift than that by the sum.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

namespace TwoShiftsSanity

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

/-- Value. The isomorphism and its inverse are the identity on elements. -/
theorem shiftFunctorCompIso_apply (M : Mod A) (s t r : ℤ) (h : t + s = r) (m : M.carrier) :
    ((shiftFunctorCompIso A s t r h).hom.app M).toLinearMap m = m ∧
      ((shiftFunctorCompIso A s t r h).inv.app M).toLinearMap m = m :=
  ⟨rfl, rfl⟩

/-- Value. The grading moves up: the elements of degree `d` of `M` are those of degree `d + s + t`
in the module shifted by `s` and then by `t`. -/
theorem grading_shift_shift (M : Mod A) (s t d : ℤ) :
    ((M.shift s).shift t).grading (d + s + t) = M.grading d := by
  change M.grading (d + s + t - t - s) = M.grading d
  rw [add_sub_cancel_right, add_sub_cancel_right]

/-- Property. The two ways from three shifts to one agree. -/
theorem shiftFunctorCompIso_assoc (s t u a b c : ℤ) (ha : t + s = a) (hb : u + t = b)
    (hc : u + a = c) (M : Mod A) :
    (Mod.shiftFunctor A u).map ((shiftFunctorCompIso A s t a ha).hom.app M) ≫
        (shiftFunctorCompIso A a u c hc).hom.app M =
      (shiftFunctorCompIso A t u b hb).hom.app ((Mod.shiftFunctor A s).obj M) ≫
        (shiftFunctorCompIso A s b c (by rw [← hb, add_assoc, ha, hc])).hom.app M :=
  rfl

/-- Property. The shifts are equivalences: the shift by `-t` undoes the shift by `t`. -/
theorem isEquivalence_shiftFunctor (t : ℤ) : (Mod.shiftFunctor A t).IsEquivalence := by
  let e : Mod.shiftFunctor A 0 ≅ 𝟭 (Mod A) := NatIso.ofComponents fun M => M.shiftZeroIso
  exact (CategoryTheory.Equivalence.mk _ (Mod.shiftFunctor A (-t))
    (e.symm ≪≫ (shiftFunctorCompIso A t (-t) 0 (neg_add_cancel t)).symm)
    (shiftFunctorCompIso A (-t) t 0 (add_neg_cancel t) ≪≫ e)).isEquivalence_functor

/-- Example. Over a nontrivial ring the point shifted by `s` and then by `t` is the point shifted
by `r` only if `t + s = r`. -/
theorem nonempty_iso_iff [Nontrivial k] [Fact p.Prime] (s t r : ℤ) :
    Nonempty (((Mod.regular (Ground.alg k p δ)).shift s).shift t ≅
      (Mod.regular (Ground.alg k p δ)).shift r) ↔ t + s = r := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => ⟨(shiftFunctorCompIso _ s t r h).app _⟩⟩
  by_contra h
  let P := Mod.regular (Ground.alg k p δ)
  have h₁ : (1 : k) ∈ P.grading (t + s - t - s) := by
    change (1 : k) ∈ (if t + s - t - s = 0 then (⊤ : Submodule k k) else ⊥)
    rw [if_pos (by ring)]
    trivial
  let y : k := e.hom.toLinearMap (1 : k)
  have h₂ : y ∈ (if t + s - r = 0 then (⊤ : Submodule k k) else ⊥) := e.hom.map_mem (t + s) _ h₁
  rw [if_neg fun h' => h (sub_eq_zero.1 h'), Submodule.mem_bot] at h₂
  let z : k := e.inv.toLinearMap y
  have h₃ : z = 1 := congrArg (fun f => f.toLinearMap (1 : k)) e.hom_inv_id
  exact one_ne_zero (α := k) (h₃.symm.trans ((congrArg e.inv.toLinearMap h₂).trans (map_zero _)))

end TwoShiftsSanity

end Published5.PDG

end

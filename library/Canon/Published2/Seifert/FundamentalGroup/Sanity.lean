import Canon.Published2.Seifert.FundamentalGroup
import Canon.Surface.Wajnryb
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.Module

/-!
# Tests of the presentation of the fundamental group of a Seifert fibration

Elements present a group in this sense exactly if the free group on letters for them maps onto the
group and its kernel is the normal closure of the words of the source's presentation.
-/

namespace Published2.Seifert.FundamentalGroupSanity

open Function FreeGroup
open scoped commutatorElement

/-- Letters for the generators. -/
inductive Letter (r g : ℕ)
  | h
  | a (i : Fin r)
  | u (j : Fin g)
  | v (j : Fin g)

variable {G : Type*} [Group G] {r g : ℕ}

/-- The word `a₁ ⋯ a_r ⁅u₁, v₁⁆ ⋯ ⁅u_g, v_g⁆`. -/
def boundary (r g : ℕ) : FreeGroup (Letter r g) :=
  (List.ofFn fun i ↦ of (.a i)).prod *
    (List.ofFn fun j ↦ ⁅of (.u j : Letter r g), of (.v j : Letter r g)⁆).prod

/-- The relators: the words `⁅h, x⁆` for the letters `x`, the words `a i ^ αᵢ * h ^ βᵢ`, and the
word `a₁ ⋯ a_r ⁅u₁, v₁⁆ ⋯ ⁅u_g, v_g⁆ h⁻ᵇ`. -/
def relators (b : ℤ) (p : Fin r → ℕ × ℤ) (g : ℕ) : Set (FreeGroup (Letter r g)) :=
  {w | (∃ x, w = ⁅of (.h : Letter r g), of x⁆) ∨ (∃ i, w = of (.a i) ^ (p i).1 * of .h ^ (p i).2) ∨
    w = boundary r g * (of .h ^ b)⁻¹}

/-- The homomorphism that sends the letters to the elements. -/
def word (a : Fin r → G) (u v : Fin g → G) (h : G) : FreeGroup (Letter r g) →* G :=
  FreeGroup.lift fun
    | .h => h
    | .a i => a i
    | .u j => u j
    | .v j => v j

/-- The relations hold if and only if the relators are sent to `1`. -/
theorem satisfiesRelations_iff {b : ℤ} {p : Fin r → ℕ × ℤ} {a : Fin r → G} {u v : Fin g → G}
    {h : G} : SatisfiesRelations b p a u v h ↔ ∀ w ∈ relators b p g, word a u v h w = 1 := by
  have h₁ : word a u v h (boundary r g * (of .h ^ b)⁻¹) =
      (List.ofFn a).prod * (List.ofFn fun j ↦ ⁅u j, v j⁆).prod * (h ^ b)⁻¹ := by
    simp [word, boundary, map_list_prod, List.map_ofFn, comp_def, map_commutatorElement]
  constructor
  · rintro ⟨ha, hu, hv, hp, hb⟩ w (⟨x, rfl⟩ | ⟨i, rfl⟩ | rfl)
    · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      rcases x with _ | i | j | j
      · exact .refl _
      · simpa [word] using ha i
      · simpa [word] using hu j
      · simpa [word] using hv j
    · simpa [word] using hp i
    · rw [h₁, hb, mul_inv_cancel]
  · intro H
    have hc (x : Letter r g) : Commute h (word a u v h (of x)) := by
      have := H _ (.inl ⟨x, rfl⟩)
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at this
      simpa [word] using this
    refine ⟨fun i ↦ by simpa [word] using hc (.a i), fun j ↦ by simpa [word] using hc (.u j),
      fun j ↦ by simpa [word] using hc (.v j),
      fun i ↦ by simpa [word] using H _ (.inr (.inl ⟨i, rfl⟩)), ?_⟩
    exact mul_inv_eq_one.mp (h₁ ▸ H _ (.inr (.inr rfl)))

/-- The elements present the group if and only if the homomorphism from the free group does so with
these relators. -/
theorem isPresentation_iff {b : ℤ} {p : Fin r → ℕ × ℤ} {a : Fin r → G} {u v : Fin g → G} {h : G} :
    IsPresentation b p a u v h ↔ (word a u v h).IsPresentation (relators b p g) := by
  have hrange : (word a u v h).range =
      Subgroup.closure ({h} ∪ Set.range a ∪ Set.range u ∪ Set.range v) := by
    rw [word, FreeGroup.range_lift_eq_closure]
    congr 1
    ext x
    constructor
    · rintro ⟨_ | i | j | j, rfl⟩ <;> simp
    · rintro (((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      exacts [⟨.h, rfl⟩, ⟨.a i, rfl⟩, ⟨.u j, rfl⟩, ⟨.v j, rfl⟩]
  constructor
  · rintro ⟨hrel, htop, hom⟩
    refine ⟨MonoidHom.range_eq_top.mp (hrange.trans htop), le_antisymm (fun w hw ↦ ?_) ?_⟩
    · let q := PresentedGroup.mk (relators b p g)
      have hq : word (fun i ↦ q (of (.a i))) (fun j ↦ q (of (.u j))) (fun j ↦ q (of (.v j)))
          (q (of .h)) = q := by
        ext x
        cases x <;> simp [word]
      obtain ⟨f, hh, ha, hu, hv⟩ := hom (satisfiesRelations_iff.mpr fun w hw ↦
        (DFunLike.congr_fun hq w).trans (PresentedGroup.one_of_mem hw))
      have hf : f.comp (word a u v h) = q := by
        ext x
        cases x <;> simp [word, *]
      exact PresentedGroup.mk_eq_one_iff.mp
        ((DFunLike.congr_fun hf w).symm.trans ((congrArg f hw).trans f.map_one))
    · exact Subgroup.normalClosure_le_normal (satisfiesRelations_iff.mp hrel)
  · rintro ⟨hsurj, hker⟩
    refine ⟨satisfiesRelations_iff.mpr fun w hw ↦ ?_, hrange ▸ MonoidHom.range_eq_top.mpr hsurj, ?_⟩
    · exact MonoidHom.mem_ker.mp (hker ▸ Subgroup.subset_normalClosure hw)
    · intro K _ a' u' v' h' hrel
      have hle : (word a u v h).ker ≤ (word a' u' v' h').ker :=
        hker ▸ Subgroup.normalClosure_le_normal (satisfiesRelations_iff.mp hrel)
      refine ⟨(word a u v h).liftOfSurjective hsurj ⟨_, hle⟩, ?_⟩
      have hl (x : Letter r g) := MonoidHom.liftOfRightInverse_comp_apply _ _
        (Function.rightInverse_surjInv hsurj) ⟨_, hle⟩ (of x)
      exact ⟨by simpa [word] using hl .h, fun i ↦ by simpa [word] using hl (.a i),
        fun j ↦ by simpa [word] using hl (.u j), fun j ↦ by simpa [word] using hl (.v j)⟩

/-- A circle bundle over the sphere with `b = n` has the cyclic group of order `n`, generated by the
class of a fibre: for `n ≥ 1` the bundle is a lens space, and for `n = 0` it is `S² × S¹`. -/
theorem isPresentation_zmod (n : ℕ) : IsPresentation (r := 0) (g := 0) n ![] ![] ![] ![]
    (Multiplicative.ofAdd (1 : ZMod n)) := by
  refine ⟨⟨nofun, nofun, nofun, nofun, by simp [← ofAdd_nsmul]⟩, ?_, ?_⟩
  · refine (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    have : Multiplicative.ofAdd (1 : ZMod n) ^ k = x := by
      rw [← ofAdd_zsmul, zsmul_one, hk, ofAdd_toAdd]
    exact this ▸ Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k
  · intro K _ a' u' v' h' hrel
    have hn : h' ^ n = 1 := by simpa using hrel.prod_mul_prod.symm
    let f : ZMod n →+ Additive K :=
      ZMod.lift n ⟨zmultiplesHom _ (.ofMul h'), by simp [← ofMul_pow, hn]⟩
    have hf : f 1 = .ofMul h' := by
      rw [← Int.cast_one, ZMod.lift_coe]
      simp
    exact ⟨f.toMultiplicativeLeft, congrArg Additive.toMul hf, nofun, nofun, nofun⟩

/-- A circle bundle over the sphere with `b = 1` is the 3-sphere: only the trivial group is
presented in this way. -/
theorem eq_one_of_isPresentation {h : G}
    (H : IsPresentation (r := 0) (g := 0) 1 ![] ![] ![] ![] h) (x : G) : x = 1 := by
  have hh : h = 1 := by simpa using H.prod_mul_prod.symm
  have := H.closure_eq_top
  simp only [hh, Set.range_eq_empty, Set.union_empty, Subgroup.closure_singleton_one] at this
  exact Subgroup.mem_bot.mp (this ▸ Subgroup.mem_top x)

/-- The Poincaré sphere, with the invariants `(-1; (2, 1), (3, 1), (5, 1))`, is a homology sphere:
in a commutative group the relations hold for the trivial elements alone. -/
theorem poincare {A : Type*} [CommGroup A] {a : Fin 3 → A} {u v : Fin 0 → A} {h : A}
    (H : SatisfiesRelations (-1) ![(2, 1), (3, 1), (5, 1)] a u v h) : h = 1 ∧ ∀ i, a i = 1 := by
  have h₀ := congrArg Additive.ofMul (H.pow_mul_zpow 0)
  have h₁ := congrArg Additive.ofMul (H.pow_mul_zpow 1)
  have h₂ := congrArg Additive.ofMul (H.pow_mul_zpow 2)
  have h₃ := congrArg Additive.ofMul H.prod_mul_prod
  simp [List.ofFn_succ] at h₀ h₁ h₂ h₃
  have hh : Additive.ofMul h = 0 := by
    linear_combination (norm := module) 15 • h₀ + 10 • h₁ + 6 • h₂ - 30 • h₃
  rw [hh] at h₀ h₁ h₂ h₃
  have h₄ : Additive.ofMul (a 0) = 0 := by
    linear_combination (norm := module) 15 • h₃ - 7 • h₀ - 5 • h₁ - 3 • h₂
  have h₅ : Additive.ofMul (a 1) = 0 := by
    linear_combination (norm := module) 10 • h₃ - 5 • h₀ - 3 • h₁ - 2 • h₂
  have h₆ : Additive.ofMul (a 2) = 0 := by
    linear_combination (norm := module) 6 • h₃ - 3 • h₀ - 2 • h₁ - h₂
  exact ⟨hh, Fin.forall_fin_succ.mpr ⟨h₄, Fin.forall_fin_two.mpr ⟨h₅, h₆⟩⟩⟩

/-- The quaternion group of order `8` with the invariants `(-1; (2, 1), (2, 1), (2, 1))`: the
elements `i`, `j`, `i j` and `h = -1` satisfy the relations. -/
theorem quaternion : SatisfiesRelations (-1) ![(2, 1), (2, 1), (2, 1)]
    ![QuaternionGroup.a (1 : ZMod (2 * 2)), .xa 0, .xa 3] ![] ![] (.a 2) :=
  ⟨by unfold Commute SemiconjBy; decide, nofun, nofun, by decide, by decide⟩

end Published2.Seifert.FundamentalGroupSanity

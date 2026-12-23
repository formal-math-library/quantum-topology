/-
Tests for the colour sum of a framed link.
-/
import Canon.ReshetikhinTuraev.ColourSum
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.ReshetikhinTuraev.ColourSum
import Canon.Lemmas.ReshetikhinTuraev.CyclicHopf
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for `ReshetikhinTuraev.IsColourSum`

* The empty link has exactly the sum `1`, for every ribbon structure, and there is no sum for an
  automorphism that is no ribbon structure.
* In the semion category over `ℂ`, whose generator has dimension `1` and twist `i`: with the
  generator as the only colour every framed link has exactly the sum `i` to the power the sum of
  the entries of its linking matrix, so the unknots with framings `1` and `-1` have exactly `i`
  and `-i`; with both lines as colours a knot with framing `a` has exactly `1 + i ^ a`, so the
  unknot with framing `0` has `2`, and so has the Hopf link with framings `0`.
* With the other ribbon structure of the semion category, where the generator has dimension
  `-1`, the unknot with framing `0` coloured by the generator has exactly `1 = (-1) * (-1)`.
-/

namespace ReshetikhinTuraev

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat groupCohomology
open scoped Manifold

open braidClosureValue

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {J : Type*}
  [Fintype J] {θ : 𝟭 C ≅ 𝟭 C} {V : J → C} [HasBiproduct V]

theorem not_isColourSum_of_not_isRibbon (hθ : ¬ IsRibbon θ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (z : k) :
    ¬ IsColourSum k θ V L z :=
  fun h => hθ h.1

theorem isColourSum_empty_iff (hθ : IsRibbon θ) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (z : k) :
    IsColourSum k θ V L z ↔ z = 1 := by
  have hval : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 0 → Component w},
      Braid.IsFramedClosure w L e →
        kirbySum k θ V w = 1 := by
    intro n w e h
    have hn : n = 0 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact hn
      · obtain ⟨c, -⟩ := h.bijective.2 (Component.mk w ⟨0, hn⟩)
        exact c.elim0
    subst hn
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun l _ => l.1.elim0
    have : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
      ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
    rw [kirbySum, Fintype.sum_unique, Fintype.prod_empty, one_mul]
    have hnil : colouredTrace θ V ([] : List (Fin (0 - 1) × Bool)) default = 𝟙 (𝟙_ C) := by
      have h0 : (BraidRep.rep (⨁ V) 0 (Braid.BraidGroup.mk 0
          (FreeGroup.mk ([] : List (Fin (0 - 1) × Bool))))).hom = 𝟙 _ := rfl
      unfold colouredTrace
      rw [h0, Category.comp_id]
      exact ribbonDim_unit θ hθ.1.app_unit
    rw [hnil, endScalar_id k h1]
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact hval h
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
    exact ⟨hθ, n, w, e, h, (hval h).symm⟩

end General

section Semion

open TensorCat.VecG

theorem isColourSum_semion_gen_iff {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (z : ℂ) :
    IsColourSum ℂ (VecG.twist VecG.semion)
        (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo) L z ↔
      z = Complex.I ^ (∑ a, ∑ b, L.toLink.linkingMatrix L.framing a b) := by
  have hval : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → Component w},
      Braid.IsFramedClosure w L e →
        kirbySum ℂ (VecG.twist VecG.semion)
          (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo) w =
        Complex.I ^ (∑ a, ∑ b, L.toLink.linkingMatrix L.framing a b) := by
    intro n w e h
    have hs : ∑ a, ∑ b, L.toLink.linkingMatrix L.framing a b =
        ∑ c, ∑ d, linkingMatrix w c d := by
      refine Fintype.sum_bijective e h.bijective _ _ fun a => ?_
      exact Fintype.sum_bijective e h.bijective _ _ fun b => h.linkingMatrix_apply a b
    rw [kirbySum, Fintype.sum_unique, show (default : Component w → Unit) = fun _ => () from rfl,
      Finset.prod_congr rfl fun c _ => ribbonScalarDim_twist_single VecG.semion genTwo,
      Finset.prod_const_one, one_mul,
      endScalar_colouredTrace_vecG_const VecG.semion (fun _ : Unit => genTwo) (), semion_braid,
      if_pos ⟨rfl, rfl⟩, hs, Units.val_zpow_eq_zpow_val]
    rfl
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact hval h
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
    exact ⟨VecG.isRibbon_twist VecG.semion, n, w, e, h, (hval h).symm⟩

theorem isColourSum_semion_unknot_one_iff (z : ℂ) :
    IsColourSum ℂ (VecG.twist VecG.semion)
        (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo)
        (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) z ↔
      z = Complex.I := by
  rw [isColourSum_semion_gen_iff]
  simp [Knot.Link.linkingMatrix]

theorem isColourSum_semion_unknot_neg_one_iff (z : ℂ) :
    IsColourSum ℂ (VecG.twist VecG.semion)
        (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo)
        (⟨Knot.unknot.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) z ↔
      z = -Complex.I := by
  rw [isColourSum_semion_gen_iff]
  simp [Knot.Link.linkingMatrix]

theorem isColourSum_semion_knot_iff
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (z : ℂ) :
    IsColourSum ℂ (VecG.twist VecG.semion)
        (fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) g) L z ↔
      z = 1 + Complex.I ^ L.framing 0 := by
  have hval : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 1 → Component w},
      Braid.IsFramedClosure w L e →
        kirbySum ℂ (VecG.twist VecG.semion)
          (fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) g) w =
        1 + Complex.I ^ L.framing 0 := by
    intro n w e h
    let _ : Unique (Component w) :=
      { default := e 0
        uniq := fun c => by
          obtain ⟨i, rfl⟩ := h.bijective.2 c
          rw [Subsingleton.elim i 0] }
    have hw : L.framing 0 = ∑ a, ∑ b, linkingMatrix w a b := by
      rw [Fintype.sum_unique, Fintype.sum_unique]
      have := h.linkingMatrix_apply 0 0
      rwa [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl] at this
    rw [kirbySum]
    simp only [ribbonScalarDim_twist_single, Finset.prod_const_one, one_mul]
    rw [← (Equiv.funUnique (Component w) (Multiplicative (ZMod 2))).symm.sum_comp,
      show (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, genTwo} by decide,
      Finset.sum_pair one_ne_genTwo,
      show ((Equiv.funUnique (Component w) (Multiplicative (ZMod 2))).symm
        (1 : Multiplicative (ZMod 2))) = fun _ => 1 from funext fun _ => rfl,
      show ((Equiv.funUnique (Component w) (Multiplicative (ZMod 2))).symm genTwo) =
        fun _ => genTwo from funext fun _ => rfl,
      endScalar_colouredTrace_vecG_const VecG.semion (fun g => g) 1,
      endScalar_colouredTrace_vecG_const VecG.semion (fun g => g) genTwo, semion_braid,
      semion_braid, if_neg (fun h => one_ne_genTwo h.1), if_pos ⟨rfl, rfl⟩, one_zpow, Units.val_one,
      Units.val_zpow_eq_zpow_val, hw]
    rfl
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact hval h
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
    exact ⟨VecG.isRibbon_twist VecG.semion, n, w, e, h, (hval h).symm⟩

theorem isColourSum_semion_unknot_zero_iff (z : ℂ) :
    IsColourSum ℂ (VecG.twist VecG.semion)
        (fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) g)
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) z ↔
      z = 2 := by
  rw [isColourSum_semion_knot_iff]
  norm_num

/-- The character of the group with two elements that is `-1` on the generator. -/
noncomputable def signCharacter : Multiplicative (ZMod 2) →* ℂˣ where
  toFun g := if g = genTwo then -1 else 1
  map_one' := if_neg one_ne_genTwo
  map_mul' a b := by
    rcases eq_one_or_eq_genTwo a with rfl | rfl <;> rcases eq_one_or_eq_genTwo b with rfl | rfl <;>
      simp [one_ne_genTwo, genTwo_mul_genTwo]

theorem signCharacter_sq (g : Multiplicative (ZMod 2)) : signCharacter g ^ 2 = 1 := by
  rcases eq_one_or_eq_genTwo g with rfl | rfl <;> simp [signCharacter]

/-- With the twist `c g g * χ g` the semion has dimension `-1`, so the unknot with framing `0`
has the sum `(-1) * (-1) = 1`, while the plain scalar is `-1`. -/
theorem isColourSum_semion_negDim_unknot_zero_iff (z : ℂ) :
    IsColourSum ℂ (VecG.twist VecG.semion ≪≫
          VecG.charAut (mulAbelianCocycles₃.toCocycle VecG.semion) signCharacter)
        (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo)
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) z ↔
      z = 1 := by
  have hχ := isRibbon_twist_trans_charAut VecG.semion signCharacter signCharacter_sq
  have hval : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 1 → Component w},
      Braid.IsFramedClosure w (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e →
        kirbySum ℂ (VecG.twist VecG.semion ≪≫
          VecG.charAut (mulAbelianCocycles₃.toCocycle VecG.semion) signCharacter)
          (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo) w =
          1 := by
    intro n w e h
    let _ : Unique (Component w) :=
      { default := e 0
        uniq := fun c => by
          obtain ⟨i, rfl⟩ := h.bijective.2 c
          rw [Subsingleton.elim i 0] }
    have hw : linkingMatrix w default default = 0 := by
      have h0 := h.linkingMatrix_apply 0 0
      rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl] at h0
      exact h0.symm
    have hs : ∑ a, ∑ b, linkingMatrix w a b = 0 := by
      rw [Fintype.sum_unique, Fintype.sum_unique, hw]
    have hd : ribbonScalarDim ℂ (VecG.twist VecG.semion ≪≫
        VecG.charAut (mulAbelianCocycles₃.toCocycle VecG.semion) signCharacter)
        (VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo) = -1 := by
      refine (endScalar_ribbonDim_twist_trans_charAut_single VecG.semion signCharacter genTwo).trans
        ?_
      simp [signCharacter]
    rw [kirbySum, Fintype.sum_unique, show (default : Component w → Unit) = fun _ => () from rfl,
      Fintype.prod_unique,
      endScalar_colouredTrace_vecG_const_of_isTwist VecG.semion hχ.1 (fun _ : Unit => genTwo) (),
      hd, hs, zpow_zero, Units.val_one, mul_one, (odd_of_unique_component hw).neg_one_pow]
    norm_num
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact hval h
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := Knot.IntFramedLink.exists_isFramedClosure
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    exact ⟨hχ, n, w, e, h, (hval h).symm⟩

theorem existsUnique_iso_semion_line (S : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
    [Simple S] :
    ∃! x : ZMod 2, Nonempty
      (S ≅ VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) (Multiplicative.ofAdd x)) := by
  obtain ⟨g, hg⟩ := (simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)).surjective
    (SimpleClass.mk S)
  rw [simpleClassEquiv_apply] at hg
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hg
  refine ⟨g.toAdd, ⟨e.symm⟩, fun y hy => ?_⟩
  obtain ⟨e'⟩ := hy
  refine congrArg Multiplicative.toAdd (a₁ := Multiplicative.ofAdd y) ?_
  refine (simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)).injective ?_
  rw [simpleClassEquiv_apply, simpleClassEquiv_apply]
  exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e'.symm ≪≫ e.symm⟩

/-- The Hopf link with framings `0`, coloured by both lines of the semion, has the sum
`1 + 1 + 1 + (-1) = 2`; colourings that give both components one colour alone add up to `0`. -/
theorem isColourSum_semion_hopf_iff (z : ℂ) :
    IsColourSum ℂ (VecG.twist VecG.semion)
        (fun x : ZMod 2 =>
          VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) (Multiplicative.ofAdd x))
        (⟨(Braid.ClosedBraid.closedBraid _ id Braid.existsUnique_sameCycle_sq).toSphere,
          fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) z ↔
      z = 2 := by
  have hval : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 2 → Component w},
      Braid.IsFramedClosure w
        (⟨(Braid.ClosedBraid.closedBraid _ id Braid.existsUnique_sameCycle_sq).toSphere,
          fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) e →
        kirbySum ℂ (VecG.twist VecG.semion)
          (fun x : ZMod 2 =>
            VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) (Multiplicative.ofAdd x))
          w = 2 := by
    intro n w e h
    rw [kirbySum]
    simp only [ribbonScalarDim_twist_single, Finset.prod_const_one, one_mul]
    refine sum_endScalar_colouredTrace_hopf_cyclic (isPremodular_twist VecG.semion) ?_ ?_ ?_ ?_ ?_ h
    · intro S hS
      obtain ⟨x, ⟨i⟩, -⟩ := existsUnique_iso_semion_line S
      exact (ribbonScalarDim_eq_of_iso ℂ _ i).trans (ribbonScalarDim_twist_single _ _)
    · exact fun x => inferInstance
    · exact fun S hS => existsUnique_iso_semion_line S
    · exact fun x y => nonempty_single_tensor_single_iso _ _
    · intro x
      rw [twistScalar_twist_single, semion_braid]
      obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
      · rw [if_neg (fun h => absurd h.1 (by decide)), ZMod.val_zero, zero_pow two_ne_zero, pow_zero,
          Units.val_one]
      · rw [if_pos ⟨rfl, rfl⟩, show (1 : ZMod 2).val = 1 from rfl, one_pow, pow_one]
        rfl
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact hval h
  · rintro rfl
    exact ⟨VecG.isRibbon_twist VecG.semion, 2, _, _, Braid.isFramedClosure_sq _,
      (hval (Braid.isFramedClosure_sq _)).symm⟩

end Semion

end ReshetikhinTuraev

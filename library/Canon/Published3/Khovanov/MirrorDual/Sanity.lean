/-
Tests for the duality between the Khovanov complexes of a diagram and of its mirror image.
-/
import Canon.Published3.Khovanov.MirrorDual
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.LabelAt
import Canon.Khovanov.QuantumGrading
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# Tests for `Published3.Khovanov.mirrorDual`

* The coordinate function of an enhanced state goes, up to its sign, to the enhanced state of the
  mirror image with the other smoothings and the other labels.
* The differential of the mirror image is the transpose of the differential of the diagram, so the
  cycles of the mirror image are the functions that vanish on the boundaries.
* Both degrees change their signs.
* On the diagram of the unknot without crossings, the coefficient of `1` is sent to `x` and the
  coefficient of `x` to `1`; the Hopf link has a state for which the sign is `-1`.
-/

namespace Published3.Khovanov.MirrorDualSanity

open Diagram KhovanovB

variable {R : Type*} [CommRing R] {D : PD}

/-- Value. The coordinate function of the enhanced state `x` goes to a multiple of one enhanced
state of the mirror image: the one with the other smoothing at every crossing and the other label
at every point.  The coefficient is `-1` to the sum of the numbers of the crossings to which `x`
gives the `1`-smoothing. -/
theorem mirrorDual_proj_apply (x : EnhancedState D) (y : EnhancedState D.mirror) :
    mirrorDual R D (LinearMap.proj x) y =
      if (∀ c, y.state c = !x.state c) ∧ (∀ d, y.labelAt (.inl d) = !x.labelAt (.inl d)) ∧
          ∀ l, y.labelAt (.inr l) = !x.labelAt (.inr l) then
        (-1) ^ ∑ k : D.Crossing, if x.state k = true then (k : ℕ) else 0
      else 0 := by
  obtain ⟨z, rfl⟩ := (mirrorStateEquiv D).surjective y
  have hiff : ((∀ c, (mirrorStateEquiv D z).state c = !x.state c) ∧
      (∀ d, (mirrorStateEquiv D z).labelAt (.inl d) = !x.labelAt (.inl d)) ∧
      ∀ l, (mirrorStateEquiv D z).labelAt (.inr l) = !x.labelAt (.inr l)) ↔ z = x := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine (EnhancedState.eq_iff_label z x).2 ⟨funext fun c => Bool.not_inj (h1 c), fun d => ?_,
        fun l => Bool.not_inj (h3 l)⟩
      exact Bool.not_inj ((mirrorState_label_dartCircle z d).symm.trans (h2 d))
    · rintro rfl
      exact ⟨fun c => rfl, fun d => mirrorState_label_dartCircle z d, fun l => rfl⟩
  have hsign : ((mirrorSign x.state : ℤ) : R) =
      (-1) ^ ∑ k : D.Crossing, if x.state k = true then (k : ℕ) else 0 := by
    rw [mirrorSign, ← Finset.prod_pow_eq_pow_sum, Int.cast_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    split <;> simp
  have hval : mirrorDual R D (LinearMap.proj x) (mirrorStateEquiv D z) =
      (mirrorSign z.state : R) * (Pi.single z (1 : R) : EnhancedState D → R) x := by
    simp [mirrorDual]
  rw [hval, Pi.single_apply]
  by_cases h : z = x
  · rw [if_pos (hiff.2 h), if_pos h.symm, mul_one, h, hsign]
  · rw [if_neg fun e => h (hiff.1 e), if_neg fun e => h e.symm, mul_zero]

/-- Law. The differential of the mirror image is the transpose of the differential of the
diagram. -/
theorem differential_mirrorDual (φ : Module.Dual R (EnhancedState D → R)) :
    differential R D.mirror (mirrorDual R D φ) = mirrorDual R D (φ ∘ₗ differential R D) := by
  have hD := isMergeSplit_of_isPlanar D.isPlanar
  funext y
  obtain ⟨z, rfl⟩ := (mirrorStateEquiv D).surjective y
  rw [differential_apply, ← (mirrorStateEquiv D).sum_comp]
  simp only [mirrorStateEquiv_apply, incidence_mirrorState hD, Int.cast_mul]
  have hval : ∀ (ψ : Module.Dual R (EnhancedState D → R)) (x : EnhancedState D),
      mirrorDual R D ψ (mirrorState x) = (mirrorSign x.state : R) * ψ (Pi.single x 1) := by
    intro ψ x
    rw [← mirrorStateEquiv_apply]
    simp [mirrorDual]
  have hz : differential R D (Pi.single z (1 : R)) =
      ∑ x, (incidence D z x : R) • (Pi.single x (1 : R) : EnhancedState D → R) := by
    funext x
    rw [differential_apply, Finset.sum_apply, Fintype.sum_eq_single z, Fintype.sum_eq_single x]
    · simp
    · intro u hu
      simp [hu.symm]
    · intro u hu
      simp [hu]
  rw [hval, LinearMap.comp_apply, hz, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (mirrorSign x.state : R) * mirrorSign x.state = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) (mirrorSign_mul_self x.state)
  rw [hval, map_smul, smul_eq_mul]
  linear_combination (mirrorSign z.state : R) * incidence D z x * φ (Pi.single x 1) * h

/-- Property. A function on the chains of the diagram is a cycle of the mirror image exactly when
it vanishes on the boundaries. -/
theorem differential_mirrorDual_eq_zero_iff (φ : Module.Dual R (EnhancedState D → R)) :
    differential R D.mirror (mirrorDual R D φ) = 0 ↔ ∀ z, φ (differential R D z) = 0 := by
  rw [differential_mirrorDual, LinearEquiv.map_eq_zero_iff, LinearMap.ext_iff]
  rfl

/-- Law. The isomorphism changes the sign of both degrees: if a generator of the mirror image
occurs in the image of the coordinate function of a generator `x`, then its homological degree and
its quantum degree are those of `x` with the other signs.  Here the curves of the two diagrams run
in the same directions. -/
theorem degree_of_mirrorDual_ne_zero (o : D.Orientation) (o' : D.mirror.Orientation)
    (ho : ∀ d, o'.out d = o.out d) (x : EnhancedState D) (y : EnhancedState D.mirror)
    (hy : mirrorDual R D (LinearMap.proj x) y ≠ 0) :
    y.homologicalDegree o' = -x.homologicalDegree o ∧
      y.quantumDegree o' = -x.quantumDegree o := by
  obtain ⟨z, rfl⟩ := (mirrorStateEquiv D).surjective y
  obtain rfl : z = x := by
    by_contra h
    refine hy ?_
    simp [mirrorDual, Ne.symm h]
  have hb : ∀ a b : Bool, (if (a != !b) = true then (1 : ℤ) else -1) =
      -(if (a != b) = true then (1 : ℤ) else -1) := by decide
  have hs : ∀ c, D.mirror.sign o' c = -D.sign o c := fun c => by
    change (if ((o'.out (c, 0) == o'.out (c, 1)) != !D.isOver (c, 1)) = true then (1 : ℤ) else -1) =
      -(if ((o.out (c, 0) == o.out (c, 1)) != D.isOver (c, 1)) = true then (1 : ℤ) else -1)
    rw [ho, ho, hb]
    rfl
  have key : ∀ ε : ℤ, (Finset.univ.filter fun c : D.mirror.Crossing =>
      D.mirror.sign o' c = ε).card =
        (Finset.univ.filter fun c : D.Crossing => D.sign o c = -ε).card := fun ε =>
    Finset.card_equiv (Equiv.refl D.Crossing) fun c => by
      have h : D.mirror.sign o' c = ε ↔ D.sign o c = -ε := by rw [hs]; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
  have hpos := key 1
  have hneg := key (-1)
  rw [neg_neg] at hneg
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset D.Crossing)) (fun c => D.sign o c = 1)
  have hnot : (Finset.univ.filter fun c : D.Crossing => ¬ D.sign o c = 1).card =
      (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card :=
    Finset.card_equiv (Equiv.refl _) fun c => by
      have h : ¬ D.sign o c = 1 ↔ D.sign o c = -1 := by unfold PD.sign; split <;> simp
      simpa using h
  rw [hnot, Finset.card_univ, Fintype.card_fin] at hcard
  have h1 := height_mirrorState z
  have h2 := qDegree_mirrorState z
  rw [mirrorStateEquiv_apply]
  simp only [EnhancedState.qDegree, EnhancedState.height] at h1 h2
  simp only [EnhancedState.quantumDegree, EnhancedState.homologicalDegree, EnhancedState.pDegree,
    hpos, hneg]
  omega

/-- Example. For the unknot without crossings, the coefficient of `1` is sent to `x`, and the
coefficient of `x` to `1`. -/
theorem mirrorDual_unknot (a b : Bool) :
    mirrorDual ℤ Example.unknot (LinearMap.proj ⟨fun c => c.elim0, fun _ => a⟩)
      ⟨fun c => c.elim0, fun _ => b⟩ = if b = !a then 1 else 0 := by
  rw [mirrorDual_proj_apply]
  revert a b
  decide +kernel

/-- Example. For the diagram of the Hopf link with two crossings, consider the generator with the
`1`-smoothing at the crossing `1` alone and the label `1` on its circle.  Its coefficient is sent
to minus the generator of the mirror image with the `1`-smoothing at the crossing `0` alone and the
label `x`. -/
theorem mirrorDual_hopf :
    mirrorDual ℤ Example.hopf (LinearMap.proj ⟨![false, true], fun _ => false⟩)
      ⟨![true, false], fun _ => true⟩ = -1 := by
  rw [mirrorDual_proj_apply]
  decide +kernel

end Published3.Khovanov.MirrorDualSanity

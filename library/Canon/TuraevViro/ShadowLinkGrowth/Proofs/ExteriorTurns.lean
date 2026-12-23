/-
The effect of the symmetries of the octahedral coordinates on orientations.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopSigns
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorModel

/-!
# Signs of the symmetries of the octahedral coordinates

The hyperplane of the barycentric coordinates is space by
`q ↦ (5/6 - q 0 - q 1, q 2, 1/2 - q 0)`.  In these coordinates a permutation of the four
barycentric coordinates acts on orientations by its sign and the two sign changes of the charts
reverse them.

## Main results

* `FundamentalShadowLink.turns_permPoint`, `FundamentalShadowLink.turns_flipPoint`.
-/

noncomputable section

open Set Topology KneserMilnor DoubleModels

namespace FundamentalShadowLink

/-- The space of the chart coordinates. -/
abbrev CoordSpace : Type := EuclideanSpace ℝ (Fin 3)

/-- The family of space, negated for `true`. -/
def signClass (b : Bool) : ClassFamily 3 Space3.{0} := if b then -stdClass else stdClass

theorem signClass_not (b : Bool) : signClass (!b) = -signClass b := by
  cases b <;> simp [signClass]

theorem isFamilyOn_signClass (b : Bool) {U : Set Space3.{0}} (hU : IsOpen U) :
    IsFamilyOn (signClass b) U := by
  cases b
  · simpa [signClass] using isFamilyOn_stdClass_of_isOpen hU
  · simpa [signClass] using (isFamilyOn_stdClass_of_isOpen hU).neg

theorem signClass_ne_not (b : Bool) (x : Space3.{0}) : signClass b x ≠ signClass (!b) x := by
  rw [signClass_not]
  exact (isFamilyOn_signClass b isOpen_univ).ne_neg (mem_univ x)

/-- The map of space acts on its orientations by the sign `b`, `true` for reversing. -/
def Turns (b : Bool) (f : CoordSpace → CoordSpace) : Prop :=
  ∀ x : Space3.{0}, Carries stdClass (signClass b) (liftMap f) x

theorem Turns.carries {b : Bool} {f : CoordSpace → CoordSpace} (h : Turns b f) (a : Bool)
    (x : Space3.{0}) :
    Carries (signClass a) (signClass (xor a b)) (liftMap f) x := by
  cases a
  · simpa [signClass] using h x
  · rw [Bool.true_xor, signClass_not]
    simpa [signClass] using (h x).neg

theorem Turns.comp {b c : Bool} {f f' : CoordSpace → CoordSpace} (h : Turns b f) (h' : Turns c f') :
    Turns (xor b c) (f' ∘ f) := fun x => (h x).comp (h'.carries b _)

theorem Turns.unique {b c : Bool} {f : CoordSpace → CoordSpace} (h : Turns b f) (h' : Turns c f) :
    b = c := by
  by_contra hne
  have e : c = !b := by cases b <;> cases c <;> simp_all
  exact signClass_ne_not b _ (e ▸ (h ⟨0⟩).unique (h' ⟨0⟩))

theorem exists_turns {f : CoordSpace → CoordSpace} (hf : IsOpenEmbedding f) : ∃ b, Turns b f := by
  rcases carries_liftMap_dichotomy.{0} hf with h | h
  · exact ⟨false, fun x => by simpa [signClass] using h x⟩
  · exact ⟨true, fun x => by simpa [signClass] using h x⟩

theorem turns_id : Turns false id := fun x => Carries.self stdClass x

/-- A conjugate acts alike. -/
theorem Turns.conj {b : Bool} {f f' : CoordSpace → CoordSpace} (h : Turns b f)
    (e : CoordSpace ≃ₜ CoordSpace)
    (he : ∀ x, e (f' x) = f (e x)) : Turns b f' := by
  obtain ⟨s, hs⟩ := exists_turns e.isOpenEmbedding
  obtain ⟨s', hs'⟩ := exists_turns e.symm.isOpenEmbedding
  have h0 : xor s s' = false := by
    refine (hs.comp hs').unique ?_
    rw [e.symm_comp_self]
    exact turns_id
  have e' : f' = e.symm ∘ f ∘ e := funext fun x => by
    rw [Function.comp_apply, Function.comp_apply, ← he, e.symm_apply_apply]
  rw [e']
  convert (hs.comp h).comp hs' using 1
  cases s <;> cases s' <;> cases b <;> simp_all

/-- A map that a change of coordinates takes to the reflection reverses orientations. -/
theorem turns_of_conj_reflect {f : CoordSpace → CoordSpace} (e : CoordSpace ≃ₜ CoordSpace)
    (he : ∀ x, e (f x) = reflect 3 (e x)) : Turns true f :=
  Turns.conj (fun x => by simpa [signClass] using carries_reflect x) e he

/-- The barycentric coordinates of a point of space. -/
def stdCoords (y : CoordSpace) : Fin 4 → ℝ :=
  ![1 / 2 - y 2, 1 / 3 + y 2 - y 0, y 1, 1 / 6 + y 0 - y 1]

/-- The point of space of barycentric coordinates. -/
def ofCoords (r : Fin 4 → ℝ) : CoordSpace := WithLp.toLp 2 ![5 / 6 - r 0 - r 1, r 2, 1 / 2 - r 0]

theorem sum_stdCoords (y : CoordSpace) : ∑ n, stdCoords y n = 1 := by
  simp [stdCoords, Fin.sum_univ_four]
  ring

theorem ofCoords_stdCoords (y : CoordSpace) : ofCoords (stdCoords y) = y := by
  ext n
  fin_cases n <;> simp [ofCoords, stdCoords]
  ring

theorem stdCoords_ofCoords {r : Fin 4 → ℝ} (h : ∑ n, r n = 1) : stdCoords (ofCoords r) = r := by
  rw [Fin.sum_univ_four] at h
  funext n
  fin_cases n <;> simp [ofCoords, stdCoords] <;> linarith

theorem continuous_stdCoords : Continuous stdCoords := by
  refine continuous_pi fun n => ?_
  fin_cases n <;> simp [stdCoords] <;> fun_prop

theorem continuous_ofCoords : Continuous ofCoords := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n => ?_)
  fin_cases n <;> simp <;> fun_prop

/-- A permutation of the barycentric coordinates, read in space. -/
def permPoint (p : Equiv.Perm (Fin 4)) : CoordSpace ≃ₜ CoordSpace where
  toFun y := ofCoords (stdCoords y ∘ p)
  invFun y := ofCoords (stdCoords y ∘ p.symm)
  left_inv y := by
    show ofCoords (stdCoords (ofCoords (stdCoords y ∘ p)) ∘ p.symm) = y
    rw [stdCoords_ofCoords (r := stdCoords y ∘ p) ((Equiv.sum_comp p _).trans (sum_stdCoords y))]
    simp [Function.comp_assoc, ofCoords_stdCoords]
  right_inv y := by
    show ofCoords (stdCoords (ofCoords (stdCoords y ∘ p.symm)) ∘ p) = y
    rw [stdCoords_ofCoords (r := stdCoords y ∘ p.symm)
      ((Equiv.sum_comp p.symm _).trans (sum_stdCoords y))]
    simp [Function.comp_assoc, ofCoords_stdCoords]
  continuous_toFun := continuous_ofCoords.comp
    (continuous_pi fun n => (continuous_apply (p n)).comp continuous_stdCoords)
  continuous_invFun := continuous_ofCoords.comp
    (continuous_pi fun n => (continuous_apply (p.symm n)).comp continuous_stdCoords)

theorem permPoint_ofCoords (p : Equiv.Perm (Fin 4)) {r : Fin 4 → ℝ} (h : ∑ n, r n = 1) :
    permPoint p (ofCoords r) = ofCoords (r ∘ p) := by
  show ofCoords (stdCoords (ofCoords r) ∘ p) = _
  rw [stdCoords_ofCoords h]

theorem permPoint_mul (p q : Equiv.Perm (Fin 4)) :
    (permPoint (q * p) : CoordSpace → CoordSpace) = permPoint p ∘ permPoint q := funext fun y =>
  (permPoint_ofCoords p ((Equiv.sum_comp q _).trans (sum_stdCoords y))).symm

theorem permPoint_one : (permPoint 1 : CoordSpace → CoordSpace) = id :=
  funext fun y => ofCoords_stdCoords y

/-- Whether a permutation is odd. -/
def oddPerm (p : Equiv.Perm (Fin 4)) : Bool := decide (Equiv.Perm.sign p = -1)

theorem oddPerm_mul (p q : Equiv.Perm (Fin 4)) :
    oddPerm (p * q) = xor (oddPerm p) (oddPerm q) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h' | h' <;>
      simp [oddPerm, map_mul, h, h']

theorem oddPerm_inv (p : Equiv.Perm (Fin 4)) : oddPerm p⁻¹ = oddPerm p := by
  simp [oddPerm, Equiv.Perm.sign_inv]

/-- The exchange of the first and the third coordinate reverses orientations. -/
theorem turns_permPoint_swap : Turns true (permPoint (Equiv.swap 0 2)) := by
  let e : CoordSpace ≃ₜ CoordSpace :=
    { toFun := fun y => WithLp.toLp 2 ![y 1 + y 2 - 1 / 2, y 1 - y 2, 2 * y 0 - y 1 - y 2]
      invFun := fun v => WithLp.toLp 2 ![(v 2 + (v 0 + 1 / 2)) / 2, (v 0 + 1 / 2 + v 1) / 2,
        (v 0 + 1 / 2 - v 1) / 2]
      left_inv := fun y => by ext n; fin_cases n <;> simp
      right_inv := fun y => by ext n; fin_cases n <;> simp <;> ring
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n => by
        fin_cases n <;> simp <;> fun_prop)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n => by
        fin_cases n <;> simp <;> fun_prop) }
  refine turns_of_conj_reflect e fun y => ?_
  ext n
  fin_cases n <;>
    simp [e, permPoint, ofCoords, stdCoords, reflect_apply_zero, reflect_apply_of_ne,
      Equiv.swap_apply_def] <;> ring

/-- **A permutation acts on orientations by its sign.** -/
theorem turns_permPoint (p : Equiv.Perm (Fin 4)) : Turns (oddPerm p) (permPoint p) := by
  induction p using Equiv.Perm.swap_induction_on with
  | one =>
    rw [permPoint_one, show oddPerm 1 = false by simp [oddPerm]]
    exact turns_id
  | swap_mul p a b hab ih =>
    have hswap : Turns true (permPoint (Equiv.swap a b)) := by
      obtain ⟨c, hc⟩ := isConj_iff.1
        (Equiv.Perm.isConj_swap (show (0 : Fin 4) ≠ 2 by decide) hab)
      rw [← hc]
      refine turns_permPoint_swap.conj (permPoint c) fun y => ?_
      rw [← Function.comp_apply (f := permPoint c), ← Function.comp_apply (f := permPoint _)
        (g := permPoint c), ← permPoint_mul, ← permPoint_mul]
      congr 2
      group
    rw [permPoint_mul, oddPerm_mul,
      show oddPerm (Equiv.swap a b) = true by simp [oddPerm, Equiv.Perm.sign_swap hab]]
    exact hswap.comp ih

/-- The sign changes of the last two coordinates. -/
def flipPoint (σ τ : Bool) (y : CoordSpace) : CoordSpace :=
  WithLp.toLp 2 ![y 0, if σ then -y 1 else y 1, if τ then -y 2 else y 2]

theorem turns_flipPoint (σ τ : Bool) : Turns (xor σ τ) (flipPoint σ τ) := by
  have h0 : flipPoint false false = id := funext fun y => by
    ext n; fin_cases n <;> simp [flipPoint]
  have ht : Continuous fun y : CoordSpace => (WithLp.toLp 2 ![y 1, y 0, y 2] : CoordSpace) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n => by fin_cases n <;> simp <;> fun_prop)
  have ht' : Continuous fun y : CoordSpace => (WithLp.toLp 2 ![y 2, y 1, y 0] : CoordSpace) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n => by fin_cases n <;> simp <;> fun_prop)
  have h1 : Turns true (flipPoint true false) := by
    refine turns_of_conj_reflect
      { toFun := fun y => WithLp.toLp 2 ![y 1, y 0, y 2]
        invFun := fun y => WithLp.toLp 2 ![y 1, y 0, y 2]
        left_inv := fun y => by ext n; fin_cases n <;> simp
        right_inv := fun y => by ext n; fin_cases n <;> simp
        continuous_toFun := ht
        continuous_invFun := ht } fun y => ?_
    ext n
    fin_cases n <;> simp [flipPoint, reflect_apply_zero, reflect_apply_of_ne]
  have h2 : Turns true (flipPoint false true) := by
    refine turns_of_conj_reflect
      { toFun := fun y => WithLp.toLp 2 ![y 2, y 1, y 0]
        invFun := fun y => WithLp.toLp 2 ![y 2, y 1, y 0]
        left_inv := fun y => by ext n; fin_cases n <;> simp
        right_inv := fun y => by ext n; fin_cases n <;> simp
        continuous_toFun := ht'
        continuous_invFun := ht' } fun y => ?_
    ext n
    fin_cases n <;> simp [flipPoint, reflect_apply_zero, reflect_apply_of_ne]
  have h3 : flipPoint true true = flipPoint false true ∘ flipPoint true false := funext fun y => by
    ext n; fin_cases n <;> simp [flipPoint]
  cases σ <;> cases τ
  · rw [h0]; exact turns_id
  · exact h2
  · exact h1
  · rw [h3]; exact h1.comp h2

end FundamentalShadowLink

end

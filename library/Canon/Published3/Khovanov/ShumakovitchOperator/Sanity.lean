/-
Tests for Shumakovitch's operator on Khovanov chains.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Links3.Khovanov.Circles
import Canon.Lemmas.Links3.Khovanov.LabelDegree
import Canon.Published3.Khovanov.ShumakovitchOperator

/-!
# Tests for Shumakovitch's operator

* Values: on one circle `ν` sends `x` to `1` and `1` to `0`; on two circles it sends `x ⊗ x` to
  `1 ⊗ x + x ⊗ 1`.
* It keeps the height and raises the degree by two.
* In characteristic two `ν X + X ν = 1` for multiplication by `x` at any arc, `ν` commutes with
  the Khovanov differential and squares to zero.  Hence it is acyclic on chains and on homology.
* Over the integers it does not square to zero.
-/

namespace Published3.Khovanov.ShumakovitchSanity

open Diagram KhovanovB

universe u

variable (R : Type u) [CommRing R] {D : PD}

/-- The image of a basis vector: one circle labelled `x` becomes `1`, in all possible ways. -/
theorem shumakovitchNu_single (S : EnhancedState D) :
    shumakovitchNu R D (Pi.single S 1) =
      ∑ C with S.label C = true, Pi.single ⟨S.state, Function.update S.label C false⟩ 1 := by
  rw [← Pi.basisFun_apply, shumakovitchNu, Module.Basis.constr_basis]

/-- The coefficient of `ν f` at an enhanced state: the sum of the coefficients of `f` at the
enhanced states in which one circle labelled `1` is labelled `x` instead. -/
theorem shumakovitchNu_apply (f : EnhancedState D → R) (T : EnhancedState D) :
    shumakovitchNu R D f T =
      ∑ C with T.label C = false, f ⟨T.state, Function.update T.label C true⟩ := by
  obtain ⟨t, m⟩ := T
  have key (s : D.State) (l : D.Circle s → Bool) :
      (∑ C with l C = true, (Pi.single ⟨s, Function.update l C false⟩ 1 : EnhancedState D → R))
        ⟨t, m⟩ = ∑ C with m C = false, if (⟨s, l⟩ : EnhancedState D) =
          ⟨t, Function.update m C true⟩ then 1 else 0 := by
    rw [Finset.sum_apply]
    by_cases hs : s = t
    · subst hs
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => ?_
      simp only [Pi.single_apply, EnhancedState.mk.injEq, heq_eq_eq, true_and, ← ite_and]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨h, rfl⟩
        simp [← h]
      · rintro ⟨h, rfl⟩
        simp [← h]
    · rw [Finset.sum_eq_zero fun C _ => Pi.single_eq_of_ne (by simp [Ne.symm hs]) _,
        Finset.sum_eq_zero fun C _ => if_neg (by simp [hs])]
  rw [shumakovitchNu, Module.Basis.constr_apply_fintype, Finset.sum_apply]
  simp only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Pi.smul_apply, key, smul_eq_mul,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- On an enhanced state without a label `x` the operator vanishes. -/
theorem shumakovitchNu_single_of_forall (S : EnhancedState D) (h : ∀ C, S.label C = false) :
    shumakovitchNu R D (Pi.single S 1) = 0 := by
  rw [shumakovitchNu_single]
  exact Finset.sum_eq_zero fun C hC => by simp [h C] at hC

/-- The operator keeps the height and raises the degree by two: it is of bidegree `(0, 2)`. -/
theorem shumakovitchNu_mem_bracketPiece {i j : ℤ} {f : EnhancedState D → R}
    (hf : f ∈ bracketPiece R D i j) : shumakovitchNu R D f ∈ bracketPiece R D i (j + 2) := by
  intro T hT
  rw [shumakovitchNu_apply] at hT
  obtain ⟨C, hC, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨h1, h2⟩ := hf _ h
  have hC' : T.label C = false := by simpa using hC
  refine ⟨h1, ?_⟩
  rw [← h2]
  rw [qDegree_update_true T C hC']
  ring

/-! ### Characteristic two -/

/-- In characteristic two `ν X + X ν = 1`, where `X` is multiplication by `x` at an arc. -/
theorem shumakovitchNu_basepointMap_add (h2 : (2 : R) = 0) (a : D.Edge) (f : EnhancedState D → R) :
    shumakovitchNu R D (basepointMap R D a f) + basepointMap R D a (shumakovitchNu R D f) = f := by
  funext T
  obtain ⟨t, m⟩ := T
  rw [Pi.add_apply, shumakovitchNu_apply, basepointMap_apply, shumakovitchNu_apply]
  simp only [basepointMap_apply]
  set A := D.circleOf t a
  by_cases h : m A = true
  · rw [if_pos h]
    have e1 : (Finset.univ.filter fun C => Function.update m A false C = false) =
        insert A (Finset.univ.filter fun C => m C = false) := by
      ext C
      by_cases hC : C = A
      · simp [hC]
      · simp [hC]
    rw [e1, Finset.sum_insert (by simp [h]), add_comm, add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero, add_zero, Function.update_idem, ← h, Function.update_eq_self]
    intro C hC
    have hCA : C ≠ A := by
      rintro rfl
      simp [h] at hC
    rw [Function.update_of_ne hCA.symm, if_pos h, Function.update_comm hCA, ← two_mul, h2, zero_mul]
  · rw [if_neg h, add_zero, Finset.sum_eq_single A]
    · rw [if_pos (by simp), Function.update_idem]
      congr 2
      rw [Bool.not_eq_true] at h
      rw [← h, Function.update_eq_self]
    · intro C _ hC
      rw [Function.update_of_ne hC.symm, if_neg h]
    · intro hA
      simp [h] at hA

/-- Along one edge of the cube, the image of the enhanced state with all circles labelled `1` is
`1` or `1 ⊗ x + x ⊗ 1`; when one of its labels `x` is changed to `1` in all possible ways, every
enhanced state appears an even number of times. -/
private theorem even_sum_edgeCoeff {X A B : Type*} [Fintype X] [DecidableEq A] [Fintype B]
    [DecidableEq B] {f : X → A} {g : X → B} {p q : X} (h : CubeCommutes.MergeOrSplit f g p q)
    (hg : Function.Surjective g) (m : B → Bool) :
    Even (∑ b with m b = false, CubeCommutes.edgeCoeff f g p q CubeCommutes.mulCoeff
      CubeCommutes.comulCoeff (fun _ => false) (Function.update m b true)) := by
  by_cases he : f p = f q
  · have R := h.split he
    have hoff : ∀ b, b ≠ g p → b ≠ g q → CubeCommutes.edgeCoeff f g p q CubeCommutes.mulCoeff
        CubeCommutes.comulCoeff (fun _ => false) (Function.update m b true) = 0 := by
      intro b hb hb'
      obtain ⟨z, rfl⟩ := hg b
      have hz : f z ≠ f p := fun h1 => ((R.coarse_eq_iff z).1 h1).elim hb hb'
      refine if_neg fun h1 => ?_
      simpa using h1 z hz (he ▸ hz)
    have hval : ∀ b b', (b = g p ∧ b' = g q) ∨ (b = g q ∧ b' = g p) →
        CubeCommutes.edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff
          (fun _ => false) (Function.update m b true) =
        if (∀ z, f z ≠ f p → m (g z) = false) ∧ m b' = false then 1 else 0 := by
      intro b b' hb
      have hcond : (∀ z, f z ≠ f p → f z ≠ f q → Function.update m b true (g z) = false) ↔
          ∀ z, f z ≠ f p → m (g z) = false := by
        refine forall_congr' fun z => ?_
        rw [← he]
        constructor
        · intro h1 hz
          have h2 := h1 hz hz
          rwa [Function.update_of_ne] at h2
          rintro h3
          refine hz ((R.coarse_eq_iff z).2 ?_)
          rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact Or.inl h3
          · exact Or.inr h3
        · intro h1 hz _
          rw [Function.update_of_ne]
          · exact h1 hz
          · rintro h3
            refine hz ((R.coarse_eq_iff z).2 ?_)
            rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact Or.inl h3
            · exact Or.inr h3
      unfold CubeCommutes.edgeCoeff
      simp only [hcond]
      rw [if_pos he, ite_and]
      refine if_congr Iff.rfl ?_ rfl
      have hpq : g p ≠ g q := R.1
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Function.update_self, Function.update_of_ne hpq.symm]
        cases m (g q) <;> decide
      · rw [Function.update_self, Function.update_of_ne hpq]
        cases m (g p) <;> decide
    rw [Finset.sum_filter, Finset.sum_eq_add (g p) (g q) R.1
      (fun b _ hb => by rw [hoff b hb.1 hb.2, ite_self])
      (fun h1 => absurd (Finset.mem_univ _) h1) (fun h1 => absurd (Finset.mem_univ _) h1),
      hval _ _ (Or.inl ⟨rfl, rfl⟩), hval _ _ (Or.inr ⟨rfl, rfl⟩), ← ite_and, ← ite_and]
    exact ⟨_, congrArg _ (if_congr (by tauto) rfl rfl)⟩
  · have R := h.merge he
    rw [Finset.sum_eq_zero]
    · exact Even.zero
    · intro b _
      obtain ⟨z, rfl⟩ := hg b
      unfold CubeCommutes.edgeCoeff
      split_ifs with h1
      · by_cases hz : g z = g p
        · rw [hz, Function.update_self]
          rfl
        · have h2 := h1 z (fun h3 => hz ((R.coarse_eq_iff z).2 (Or.inl h3)))
            fun h3 => hz ((R.coarse_eq_iff z).2 (Or.inr h3))
          simp at h2
      · rfl

/-- In characteristic two the operator vanishes on the differential of an enhanced state with all
circles labelled `1`. -/
private theorem nu_differential_one (h2 : (2 : R) = 0) (s : D.State) :
    shumakovitchNu R D (differential R D (Pi.single ⟨s, fun _ => false⟩ 1)) = 0 := by
  funext T
  rw [shumakovitchNu_apply, Pi.zero_apply]
  have hd (y : EnhancedState D) : differential R D (Pi.single ⟨s, fun _ => false⟩ 1) y =
      (incidence D ⟨s, fun _ => false⟩ y : R) := by
    rw [differential_apply, Finset.sum_eq_single ⟨s, fun _ => false⟩]
    · rw [Pi.single_eq_same, one_mul]
    · intro x _ hx
      rw [Pi.single_eq_of_ne hx, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hd]
  rw [← Int.cast_sum]
  have hev : Even (∑ C with T.label C = false, incidence D ⟨s, fun _ => false⟩
      ⟨T.state, Function.update T.label C true⟩) := by
    simp only [incidence_eq_planarCube D.isPlanar]
    unfold PlanarCube.incidence
    simp only [CubeCommutes.cubeIncidence_eq]
    rw [Finset.sum_comm]
    refine Finset.even_sum _ fun c _ => ?_
    rw [← Finset.mul_sum]
    refine Even.mul_left ?_ _
    by_cases hc : s c = false ∧ T.state = Function.update s c true
    · refine (congrArg Even (Finset.sum_congr rfl fun C _ => if_pos hc)).mpr ?_
      exact even_sum_edgeCoeff (CubeCommutes.mergeOrSplit_of_forall D.circleOf
        (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs) _ _ c hc.1 hc.2)
        (D.circleOf_surjective _) T.label
    · refine (congrArg Even (Finset.sum_eq_zero fun C _ => if_neg hc)).mpr Even.zero
  obtain ⟨k, hk⟩ := hev
  rw [hk, Int.cast_add, ← two_mul, h2, zero_mul]

/-- An operator on the chains that commutes with multiplication by `x` at every arc and vanishes
on the enhanced states without a label `x` is zero. -/
private theorem eq_zero_of_commute (F : Module.End R (EnhancedState D → R))
    (hX : ∀ a f, F (basepointMap R D a f) = basepointMap R D a (F f))
    (h1 : ∀ s, F (Pi.single ⟨s, fun _ => false⟩ 1) = 0) : F = 0 := by
  have key : ∀ (n : ℕ) (S : EnhancedState D),
      (Finset.univ.filter fun C => S.label C = true).card = n → F (Pi.single S 1) = 0 := by
    intro n
    induction n with
    | zero =>
      rintro ⟨s, l⟩ hn
      obtain rfl : l = fun _ => false := by
        funext C
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
        simpa using hn (Finset.mem_univ C)
      exact h1 s
    | succ n ih =>
      rintro ⟨s, l⟩ hn
      obtain ⟨C, hC⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
      obtain ⟨a, rfl⟩ := D.circleOf_surjective s C
      have hl : l (D.circleOf s a) = true := by simpa using hC
      have h3 : basepointMap R D a
          (Pi.single ⟨s, Function.update l (D.circleOf s a) false⟩ 1) = Pi.single ⟨s, l⟩ 1 := by
        funext ⟨t, m⟩
        rw [basepointMap_apply, Pi.single_apply, Pi.single_apply, ← ite_and]
        refine if_congr ⟨?_, ?_⟩ rfl rfl
        · rintro ⟨h4, h5⟩
          obtain ⟨rfl, h6⟩ := (EnhancedState.mk.injEq ..).mp h5
          have h7 := eq_of_heq h6
          simp only at h4 h7
          congr 1
          funext C
          by_cases hC' : C = D.circleOf t a
          · rw [hC', hl, h4]
          · simpa [hC'] using congrFun h7 C
        · intro h5
          obtain ⟨rfl, h6⟩ := (EnhancedState.mk.injEq ..).mp h5
          obtain rfl := eq_of_heq h6
          exact ⟨hl, rfl⟩
      rw [← h3, hX, ih, map_zero]
      have h4 : (Finset.univ.filter fun C => l C = true) = insert (D.circleOf s a)
          (Finset.univ.filter fun C => Function.update l (D.circleOf s a) false C = true) := by
        ext C
        by_cases hC' : C = D.circleOf s a
        · simp [hC', hl]
        · simp [hC']
      have h5 : (Finset.univ.filter fun C => l C = true).card = n + 1 := hn
      rw [h4, Finset.card_insert_of_notMem (by simp)] at h5
      exact Nat.succ_injective h5
  refine (Pi.basisFun R (EnhancedState D)).ext fun S => ?_
  rw [Pi.basisFun_apply, LinearMap.zero_apply]
  exact key _ S rfl

/-- **Shumakovitch's lemma.** In characteristic two the operator commutes with the Khovanov
differential. -/
theorem shumakovitchNu_differential (h2 : (2 : R) = 0) (f : EnhancedState D → R) :
    shumakovitchNu R D (differential R D f) = differential R D (shumakovitchNu R D f) := by
  have h : shumakovitchNu R D * differential R D - differential R D * shumakovitchNu R D = 0 := by
    refine eq_zero_of_commute R _ (fun a g => ?_) fun s => ?_
    · have e1 := shumakovitchNu_basepointMap_add R h2 a (differential R D g)
      have e2 := congrArg (differential R D) (shumakovitchNu_basepointMap_add R h2 a g)
      rw [map_add, differential_basepointMap] at e2
      rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, Module.End.mul_apply, differential_basepointMap, map_sub,
        eq_sub_of_add_eq e1, eq_sub_of_add_eq e2]
      have h3 (v : EnhancedState D → R) : v + v = 0 := by
        rw [← two_smul R, h2, zero_smul]
      rw [sub_sub_sub_cancel_left, sub_eq_sub_iff_add_eq_add, h3, h3]
    · rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        nu_differential_one R h2, shumakovitchNu_single_of_forall R _ fun _ => rfl, map_zero,
        sub_zero]
  exact sub_eq_zero.1 (LinearMap.congr_fun h f)

/-- In characteristic two the operator is a differential: it squares to zero. -/
theorem shumakovitchNu_shumakovitchNu (h2 : (2 : R) = 0) (f : EnhancedState D → R) :
    shumakovitchNu R D (shumakovitchNu R D f) = 0 := by
  have h : shumakovitchNu R D * shumakovitchNu R D = 0 := by
    refine eq_zero_of_commute R _ (fun a g => ?_) fun s => ?_
    · have e1 := congrArg (shumakovitchNu R D) (shumakovitchNu_basepointMap_add R h2 a g)
      have e2 := shumakovitchNu_basepointMap_add R h2 a (shumakovitchNu R D g)
      rw [map_add] at e1
      rw [Module.End.mul_apply, Module.End.mul_apply]
      exact add_right_cancel (e1.trans (e2.symm.trans (add_comm _ _)))
    · rw [Module.End.mul_apply, shumakovitchNu_single_of_forall R _ fun _ => rfl, map_zero]
  exact LinearMap.congr_fun h f

/-- In characteristic two the operator is acyclic on the chains of a diagram with an arc: its
kernel is its range. -/
theorem ker_shumakovitchNu (h2 : (2 : R) = 0) (a : D.Edge) :
    LinearMap.ker (shumakovitchNu R D) = LinearMap.range (shumakovitchNu R D) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have h := shumakovitchNu_basepointMap_add R h2 a f
    rw [LinearMap.mem_ker.1 hf, map_zero, add_zero] at h
    exact ⟨_, h⟩
  · rintro _ ⟨f, rfl⟩
    exact shumakovitchNu_shumakovitchNu R h2 f

/-- **Shumakovitch's theorem.** In characteristic two the operator is acyclic on the Khovanov
homology of a diagram with an arc: a cycle whose image is a boundary is homologous to the image
of a cycle. -/
theorem exists_cycle_of_shumakovitchNu_eq (h2 : (2 : R) = 0) (a : D.Edge)
    {z g : EnhancedState D → R} (hz : differential R D z = 0)
    (hg : shumakovitchNu R D z = differential R D g) :
    ∃ w v, differential R D w = 0 ∧ z = shumakovitchNu R D w + differential R D v :=
  ⟨basepointMap R D a z, basepointMap R D a g,
    by rw [differential_basepointMap, hz, map_zero],
    by rw [differential_basepointMap, ← hg, shumakovitchNu_basepointMap_add R h2 a z]⟩

/-- With coefficients in the field of two elements, as in the source, the operator is a
differential that commutes with Khovanov's. -/
theorem shumakovitchNu_zmod_two (f : EnhancedState D → ZMod 2) :
    shumakovitchNu (ZMod 2) D (shumakovitchNu (ZMod 2) D f) = 0 ∧
      shumakovitchNu (ZMod 2) D (differential (ZMod 2) D f) =
        differential (ZMod 2) D (shumakovitchNu (ZMod 2) D f) :=
  ⟨shumakovitchNu_shumakovitchNu _ rfl f, shumakovitchNu_differential _ rfl f⟩

/-! ### Examples -/

/-- Value. On one circle `ν` sends `x` to `1` and `1` to zero. -/
theorem shumakovitchNu_circle :
    shumakovitchNu ℤ (circles 1) (Pi.single (labels ![true]) 1) =
        Pi.single (labels ![false]) 1 ∧
      shumakovitchNu ℤ (circles 1) (Pi.single (labels ![false]) 1) = 0 := by
  refine ⟨funext fun T => ?_, funext fun T => ?_⟩ <;>
  · simp only [shumakovitchNu_apply, Pi.single_apply]
    revert T
    decide +kernel

/-- Value. On two circles `ν` sends `x ⊗ x` to `1 ⊗ x + x ⊗ 1`. -/
theorem shumakovitchNu_two_circles :
    shumakovitchNu ℤ (circles 2) (Pi.single (labels ![true, true]) 1) =
      Pi.single (labels ![false, true]) 1 + Pi.single (labels ![true, false]) 1 := by
  funext T
  simp only [shumakovitchNu_apply, Pi.add_apply, Pi.single_apply]
  revert T
  decide +kernel

/-- Over the integers the operator is not a differential: on two circles `ν (ν (x ⊗ x))` is twice
`1 ⊗ 1`. -/
theorem shumakovitchNu_shumakovitchNu_two_circles :
    shumakovitchNu ℤ (circles 2)
        (shumakovitchNu ℤ (circles 2) (Pi.single (labels ![true, true]) 1)) =
      Pi.single (labels ![false, false]) 2 := by
  rw [shumakovitchNu_two_circles]
  funext T
  simp only [shumakovitchNu_apply, Pi.add_apply, Pi.single_apply]
  revert T
  decide +kernel

end Published3.Khovanov.ShumakovitchSanity

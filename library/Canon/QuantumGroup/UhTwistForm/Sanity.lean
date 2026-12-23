/-
Tests of the twist forms of the quantum group as partially defined functionals.
-/
import Canon.QuantumGroup.UhTwistForm
import Canon.Hadic.Core.Sanity
import Canon.QuantumGroup.UhCore.Sanity
import Canon.Lemmas.Hadic.GroupDoubleTwistUnique
import Canon.Lemmas.QuantumGroup.HadicPBW.SqrtBaseChange
import Canon.Lemmas.QuantumGroup.RMatrix.SqrtWordIndependence
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.QuantumGroup.UhTwistFormOne

/-!
# Tests for `QuantumGroup.UhB.IsTwistForm`

* Core subalgebras in general: at most one functional of each sign, with no choice of a
  presentation; its domain is the subalgebra; on it, it is the pairing of the clasp form with the
  ribbon element or its inverse, and at a member of the first family of a presentation it takes
  the coordinate of that element in the second.
* The double `D(G)` of a finite group: the two functionals exist and are `y ↦ ∑ y(a, a⁻¹)` and
  `y ↦ ∑ y(a, a)`; for the symmetric group on three letters they differ; a functional defined
  only at `0` is neither.
* The quantum group `U_√h`: at most one functional of each sign; its domain is `X_h`, so it is defined
  at `1`, and for `𝔰𝔩₂` not at the generator `E`, and neither the everywhere defined functionals
  nor those defined only at `0` qualify; the empty word and a word with a repeated first letter give none;
  two longest reduced words with the same `X_h` give the same functionals;
  the twist forms of the statement of Habiro and Lê on a core subalgebra with underlying module
  `X_h` are the functionals, and conversely a functional restricts to the twist form of every
  presentation.
* The quantum group `U_h`: at most one functional of each sign; for `𝔰𝔩₂` it takes the value `1`
  at `1`, so is not defined at `0` alone; every functional on `U_√h`
  restricts to exactly one; for `𝔰𝔩₂` it is not defined at `E`, so no everywhere defined
  functional qualifies; the empty word gives none; its values are the restricted pairings.
-/

namespace Hadic.UhTwistFormSanity

open PowerSeries CoreSanity

universe u v

section General

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
  {g : A} {B : Subalgebra k⟦X⟧ A} {hB : IsCoreSubalgebra k Δ S R g B}

/-- There is at most one twist functional of each sign. -/
theorem isTwistPartialMap_unique {ε : ℤˣ} {T T' : A →ₗ.[k⟦X⟧] k⟦X⟧}
    (h : IsTwistPartialMap k hB ε T) (h' : IsTwistPartialMap k hB ε T') : T = T' := by
  refine LinearPMap.ext (h.1.trans h'.1.symm) fun y hy hy' => ?_
  obtain ⟨ι, c', c'', hc⟩ := hB.exists_presentation
  obtain ⟨T₀, hT₀, hval⟩ := h.2 ι c' c'' hc
  obtain ⟨T₁, hT₁, hval'⟩ := h'.2 ι c' c'' hc
  have hyB : y ∈ B := (Subalgebra.mem_toSubmodule _).1 (h.1 ▸ hy)
  rw [hval ⟨y, hy⟩ ⟨y, hyB⟩ rfl, hval' ⟨y, hy'⟩ ⟨y, hyB⟩ rfl, IsTwistForm.unique k hT₀ hT₁]

/-- It is defined exactly on the subalgebra. -/
theorem isTwistPartialMap_domain {ε : ℤˣ} {T : A →ₗ.[k⟦X⟧] k⟦X⟧}
    (h : IsTwistPartialMap k hB ε T) (y : A) : y ∈ T.domain ↔ y ∈ B := by
  rw [h.1]
  rfl

/-- It is the pairing of the clasp form with `r ^ ε`. -/
theorem isTwistPartialMap_apply {ε : ℤˣ} {T : A →ₗ.[k⟦X⟧] k⟦X⟧}
    (h : IsTwistPartialMap k hB ε T) {ι : Type u} {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'')
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (z : B) (hz : (z : A) ∈ T.domain) :
    T ⟨z, hz⟩ = L ⟨twistElement k S R g ε, hB.twistElement_mem_closure k ε⟩ z := by
  obtain ⟨T₀, ⟨-, -, L', hL', rfl⟩, hval⟩ := h.2 ι c' c'' hc
  rw [hval ⟨z, hz⟩ z rfl, IsClaspForm.unique k hc.isTopologicalBasis_left hL' hL]

/-- `T₊(c'(j))` is the coordinate of the ribbon element at `c''(j)`. -/
theorem isTwistPartialMap_apply_basis {T : A →ₗ.[k⟦X⟧] k⟦X⟧}
    (h : IsTwistPartialMap k hB 1 T) {ι : Type u} [DecidableEq ι] {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'') {a : ι → k⟦X⟧}
    (ha : HasSum k (fun i => a i • (c'' i : A)) (ribbonFormula k S R g)) (j : ι)
    (hj : (c' j : A) ∈ T.domain) : T ⟨c' j, hj⟩ = a j := by
  obtain ⟨T₀, hT₀, hval⟩ := h.2 ι c' c'' hc
  rw [hval ⟨c' j, hj⟩ (c' j) rfl, IsTwistForm.apply_basis k hT₀ ha j]

/-- `T₋(c'(j))` is the coordinate of the inverse `∑ R₂ g R₁` of the ribbon element at
`c''(j)`. -/
theorem isTwistPartialMap_apply_basis_neg {T : A →ₗ.[k⟦X⟧] k⟦X⟧}
    (h : IsTwistPartialMap k hB (-1) T) {ι : Type u} [DecidableEq ι] {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'') {a : ι → k⟦X⟧}
    (ha : HasSum k (fun i => a i • (c'' i : A)) (ribbonInverse k R g)) (j : ι)
    (hj : (c' j : A) ∈ T.domain) : T ⟨c' j, hj⟩ = a j := by
  obtain ⟨T₀, hT₀, hval⟩ := h.2 ι c' c'' hc
  rw [hval ⟨c' j, hj⟩ (c' j) rfl, IsTwistForm.apply_basis_neg k hT₀ ha j]

end General

section Double

variable (k : Type) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] GroupDouble.isAdicComplete

open HopfAlgebra (antipode)

/-- In `D(G)` the two functionals exist; they are `y ↦ ∑ y(a, a⁻¹)` for the sign `1` and
`y ↦ ∑ y(a, a)` for the sign `-1`. -/
theorem exists_isTwistPartialMap_groupDouble :
    ∃ hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
      ∃ Tp Tm : HopfAlgebra.GroupDouble k⟦X⟧ G →ₗ.[k⟦X⟧] k⟦X⟧,
        IsTwistPartialMap k hB 1 Tp ∧ IsTwistPartialMap k hB (-1) Tm ∧
        (∀ y : Tp.domain, Tp y = ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a⁻¹)) ∧
        ∀ y : Tm.domain, Tm y = ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a) := by
  refine ⟨GroupDouble.isCoreSubalgebra k G,
    ⟨Subalgebra.toSubmodule ⊤, GroupDouble.twistPos k G⟩,
    ⟨Subalgebra.toSubmodule ⊤, GroupDouble.twistNeg k G⟩,
    ⟨rfl, fun ι c' c'' hc =>
      ⟨_, (GroupDouble.isTwistForm_iff_of_isClaspPresentation k G _ hc 1 _).2 rfl, ?_⟩⟩,
    ⟨rfl, fun ι c' c'' hc =>
      ⟨_, (GroupDouble.isTwistForm_iff_of_isClaspPresentation k G _ hc (-1) _).2 rfl, ?_⟩⟩,
    fun y => GroupDouble.twistPos_apply k G y, fun y => GroupDouble.twistNeg_apply k G y⟩
  · rintro ⟨y, hy⟩ ⟨z, hz⟩ rfl
    rw [if_pos rfl]
    rfl
  · rintro ⟨y, hy⟩ ⟨z, hz⟩ rfl
    rw [if_neg (by decide : ¬ ((-1 : ℤˣ) = 1))]
    rfl

/-- In the double of the symmetric group on three letters over `ℚ⟦X⟧` no functional has both
signs. -/
theorem not_isTwistPartialMap_both_groupDouble_perm :
    ∃ hB : IsCoreSubalgebra ℚ (GroupDouble.comul ℚ (Equiv.Perm (Fin 3))) (antipode ℚ⟦X⟧)
        (GroupDouble.rMatrix ℚ (Equiv.Perm (Fin 3))) 1
        (⊤ : Subalgebra ℚ⟦X⟧ (HopfAlgebra.GroupDouble ℚ⟦X⟧ (Equiv.Perm (Fin 3)))),
      ∀ T : HopfAlgebra.GroupDouble ℚ⟦X⟧ (Equiv.Perm (Fin 3)) →ₗ.[ℚ⟦X⟧] ℚ⟦X⟧,
        ¬ (IsTwistPartialMap ℚ hB 1 T ∧ IsTwistPartialMap ℚ hB (-1) T) := by
  obtain ⟨hB, hne⟩ := not_isTwistForm_groupDouble_perm
  refine ⟨hB, fun T hT => ?_⟩
  have hc := GroupDouble.isClaspPresentation ℚ (Equiv.Perm (Fin 3))
  obtain ⟨T₀, h₀, hv₀⟩ := hT.1.2 _ _ _ hc
  obtain ⟨T₁, h₁, hv₁⟩ := hT.2.2 _ _ _ hc
  have e : T₁ = T₀ := LinearMap.ext fun z => by
    have hz : (z : HopfAlgebra.GroupDouble ℚ⟦X⟧ (Equiv.Perm (Fin 3))) ∈ T.domain :=
      hT.1.1 ▸ z.2
    rw [← hv₀ ⟨z, hz⟩ z rfl, ← hv₁ ⟨z, hz⟩ z rfl]
  exact hne T₀ ⟨h₀, e ▸ h₁⟩

/-- A functional defined only at `0` is not a twist functional of `D(G)`. -/
theorem not_isTwistPartialMap_bot_groupDouble [Nontrivial k]
    (hB : IsCoreSubalgebra k (GroupDouble.comul k G) (antipode k⟦X⟧) (GroupDouble.rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) (ε : ℤˣ) :
    ¬ IsTwistPartialMap k hB ε
      (⊥ : HopfAlgebra.GroupDouble k⟦X⟧ G →ₗ.[k⟦X⟧] k⟦X⟧) := by
  intro h
  have h1 : HopfAlgebra.GroupDouble.single k⟦X⟧ (1 : G) 1 ∈
      (⊥ : HopfAlgebra.GroupDouble k⟦X⟧ G →ₗ.[k⟦X⟧] k⟦X⟧).domain :=
    (isTwistPartialMap_domain h _).2 Algebra.mem_top
  have h2 : HopfAlgebra.GroupDouble.single k⟦X⟧ (1 : G) 1 = 0 := (Submodule.mem_bot _).1 h1
  have h3 := congrFun h2 ((1 : G), (1 : G))
  rw [HopfAlgebra.GroupDouble.single_apply, if_pos rfl] at h3
  exact one_ne_zero h3

end Double

end Hadic.UhTwistFormSanity

namespace QuantumGroup.UhTwistFormSanity

open PowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsSimple}
  {w : List I} {ε : ℤˣ} {T T' : UhSqrt ℂ C →ₗ.[ℂ⟦X⟧] ℂ⟦X⟧}

/-- At most one functional of each sign, with no choice. -/
theorem unique (h : UhSqrt.IsTwistForm C hC w ε T) (h' : UhSqrt.IsTwistForm C hC w ε T') :
    T = T' := by
  obtain ⟨-, B, hB, e, hT⟩ := h
  obtain ⟨-, B', hB', e', hT'⟩ := h'
  obtain rfl : B = B' := Subalgebra.toSubmodule_injective (e.trans e'.symm)
  exact Hadic.UhTwistFormSanity.isTwistPartialMap_unique hT hT'

/-- The domain is `X_h`. -/
theorem domain_eq (h : UhSqrt.IsTwistForm C hC w ε T) :
    T.domain = UhSqrt.coreSubmodule ℂ C w := by
  obtain ⟨-, B, hB, e, hT⟩ := h
  rw [hT.1, e]

/-- It is defined at `1`. -/
theorem one_mem_domain (h : UhSqrt.IsTwistForm C hC w ε T) : (1 : UhSqrt ℂ C) ∈ T.domain :=
  (domain_eq h).symm ▸ UhCoreSanity.one_mem ℂ C w

/-- For `𝔰𝔩₂` it is not defined at the generator `E`: it is only partially defined. -/
theorem E_notMem_domain [Subsingleton I] (h : UhSqrt.IsTwistForm C hC w ε T) (i : I) :
    (UhB.E ℂ C _ i : UhSqrt ℂ C) ∉ T.domain :=
  fun hE => UhCoreSanity.E_notMem ℂ C w i (domain_eq h ▸ hE)

/-- For `𝔰𝔩₂` no everywhere defined functional is a twist form. -/
theorem not_isTwistForm_of_total [Subsingleton I] (hT : T.domain = ⊤) : ¬ UhSqrt.IsTwistForm C hC w ε T :=
  fun h => E_notMem_domain h hC.2.2.choose (hT ▸ Submodule.mem_top)

/-- For `𝔰𝔩₂` no functional defined only at `0` is a twist form. -/
theorem not_isTwistForm_of_bot [Subsingleton I] (hT : T.domain = ⊥) : ¬ UhSqrt.IsTwistForm C hC w ε T := by
  intro h
  have h1 : (1 : UhSqrt ℂ C) = 0 := (Submodule.mem_bot _).1 (hT ▸ one_mem_domain h)
  refine E_notMem_domain h hC.2.2.choose ?_
  rw [← one_mul (UhB.E ℂ C _ hC.2.2.choose : UhSqrt ℂ C), h1, zero_mul]
  exact T.domain.zero_mem

/-- For `𝔰𝔩₂` the value at `1` is `1`: the pairing of `r ^ ε` with `1` is its counit. -/
theorem apply_one [Subsingleton I] (h : UhSqrt.IsTwistForm C hC w ε T) :
    T ⟨1, one_mem_domain h⟩ = 1 := by
  obtain ⟨hw, B, hB, -, hT⟩ := h
  obtain rfl := hw.eq_singleton hC.2.2.choose
  obtain ⟨ι, c', c'', hc⟩ := hB.exists_presentation
  obtain ⟨T₀, hT₀, hval⟩ := hT.2 ι c' c'' hc
  exact (hval _ 1 rfl).trans (UhB.twistForm_one C _ hC.1 _ _ hB hT₀)

/-- The empty word gives no twist form. -/
theorem not_isTwistForm_nil : ¬ UhSqrt.IsTwistForm C hC [] ε T := fun h =>
  haveI : Nonempty I := ⟨hC.2.2.choose⟩
  C.not_isLongestWord_nil h.1

/-- A word that starts with a repeated letter gives none. -/
theorem not_isTwistForm_cons_cons_self (i : I) :
    ¬ UhSqrt.IsTwistForm C hC (i :: i :: w) ε T :=
  fun h => C.not_isLongestWord_cons_cons_self i w h.1

/-- The functionals along two longest reduced words are the same when `X_h` is the same along
both: the universal R-matrix is. -/
theorem isTwistForm_iff_of_isLongestWord {w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w')
    (h : UhSqrt.coreSubmodule ℂ C w = UhSqrt.coreSubmodule ℂ C w') :
    UhSqrt.IsTwistForm C hC w ε T ↔ UhSqrt.IsTwistForm C hC w' ε T := by
  rw [UhSqrt.IsTwistForm, UhSqrt.IsTwistForm, h,
    UhSqrt.rMatrixOp_eq_of_isLongestWord ℂ C hC.1 hw hw', and_iff_right hw, and_iff_right hw']

/-- The twist forms of the statement of Habiro and Lê are the functionals: if a core subalgebra
with underlying module `X_h` has a form which is the twist form of sign `ε` for every
presentation, that form with domain `X_h` qualifies. -/
theorem isTwistForm_of_forall (hw : C.IsLongestWord w)
    {B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C)}
    (hX : Subalgebra.toSubmodule B = UhSqrt.coreSubmodule ℂ C w)
    (hB : Hadic.IsCoreSubalgebra ℂ (UhB.comul ℂ C (UhSqrt.parameter ℂ))
      (UhB.antipode ℂ C (UhSqrt.parameter ℂ)) (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
      (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B)
    (T₀ : B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧)
    (hT₀ : ∀ {ι : Type} (c' c'' : ι → B),
      Hadic.IsClaspPresentation ℂ (UhB.antipode ℂ C (UhSqrt.parameter ℂ))
        (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w) B c' c'' →
      Hadic.IsTwistForm ℂ hB c' c'' ε T₀) :
    UhSqrt.IsTwistForm C hC w ε ⟨Subalgebra.toSubmodule B, T₀⟩ := by
  refine ⟨hw, B, hB, hX, rfl, fun ι c' c'' hc => ⟨T₀, hT₀ c' c'' hc, ?_⟩⟩
  rintro ⟨y, hy⟩ ⟨z, hz⟩ rfl
  rfl

/-- A functional restricts to the twist form of `X_h` for every presentation of the clasp
element. -/
theorem exists_hadic_isTwistForm (h : UhSqrt.IsTwistForm C hC w ε T) :
    ∃ (B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C)) (hB : Hadic.IsCoreSubalgebra ℂ
        (UhB.comul ℂ C (UhSqrt.parameter ℂ)) (UhB.antipode ℂ C (UhSqrt.parameter ℂ))
        (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
        (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B),
      Subalgebra.toSubmodule B = T.domain ∧
        ∀ {ι : Type} (c' c'' : ι → B),
          Hadic.IsClaspPresentation ℂ (UhB.antipode ℂ C (UhSqrt.parameter ℂ))
            (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w) B c' c'' →
          ∃ T₀ : B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧, Hadic.IsTwistForm ℂ hB c' c'' ε T₀ ∧
            ∀ (y : T.domain) (z : B), (y : UhSqrt ℂ C) = z → T y = T₀ z := by
  obtain ⟨-, B, hB, -, hT⟩ := h
  exact ⟨B, hB, hT.1.symm, fun {ι} c' c'' hc => hT.2 ι c' c'' hc⟩

/-! ### The functionals on `U_h` -/

variable {S S' : UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧)) →ₗ.[ℂ⟦X⟧] ℂ⟦X⟧}

omit [Fintype I] in
/-- The scalar extension `U_h → U_√h` exists and is unique. -/
theorem existsUnique_isScalarExtension :
    ∃! Θ : UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧)) →+* UhSqrt ℂ C, UhSqrt.IsScalarExtension C Θ := by
  obtain ⟨Θ, h, hE, hF, hH, -⟩ := UhCoreSanity.exists_ringHom_uhSqrt_universal.{0, 0, 0} ℂ C
  refine ⟨Θ, ⟨h, hE, hF, hH⟩, fun Θ' h' => ?_⟩
  exact UhB.ringHom_ext_of_sqrtSemilinear (RingHom.id ℂ) C _
    (fun r u => by rw [h'.1, UhB.sqrtHom_id]; rfl) (fun r u => by rw [h, UhB.sqrtHom_id]; rfl)
    (fun i => (h'.2.1 i).trans (hE i).symm) (fun i => (h'.2.2.1 i).trans (hF i).symm)
    (fun i => (h'.2.2.2 i).trans (hH i).symm)

/-- A functional on `U_√h` restricts to a functional on `U_h`. -/
theorem exists_isTwistForm_uh (h : UhSqrt.IsTwistForm C hC w ε T) :
    ∃ S, UhB.IsTwistForm C hC w ε S := by
  obtain ⟨Θ, hΘ, -⟩ := existsUnique_isScalarExtension (C := C)
  let D : Submodule ℂ⟦X⟧ (UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧))) :=
    { carrier := {x | ∃ (hx : Θ x ∈ T.domain) (p : ℂ⟦X⟧),
        T ⟨Θ x, hx⟩ = expand 2 two_ne_zero p}
      zero_mem' := ⟨by rw [map_zero]; exact T.domain.zero_mem, 0, by
        rw [show (⟨Θ 0, _⟩ : T.domain) = 0 from Subtype.ext (map_zero Θ), T.map_zero, map_zero]⟩
      add_mem' := by
        rintro x y ⟨hx, p, hp⟩ ⟨hy, q, hq⟩
        refine ⟨by rw [map_add]; exact T.domain.add_mem hx hy, p + q, ?_⟩
        rw [show (⟨Θ (x + y), _⟩ : T.domain) = ⟨Θ x, hx⟩ + ⟨Θ y, hy⟩ from
          Subtype.ext (map_add Θ x y), T.map_add, hp, hq, map_add]
      smul_mem' := by
        rintro r x ⟨hx, p, hp⟩
        refine ⟨by rw [hΘ.1]; exact T.domain.smul_mem _ hx, r * p, ?_⟩
        rw [show (⟨Θ (r • x), _⟩ : T.domain) = expand 2 two_ne_zero r • ⟨Θ x, hx⟩ from
          Subtype.ext (hΘ.1 r x), T.map_smul, hp, smul_eq_mul, map_mul] }
  have hD : ∀ x : D, ∃ p : ℂ⟦X⟧, T ⟨Θ x, x.2.1⟩ = expand 2 two_ne_zero p := fun x => x.2.2
  choose f hf using hD
  have hinj : Function.Injective (expand (R := ℂ) 2 two_ne_zero) := fun p q e => by
    ext n
    have := congrArg (coeff (2 * n)) e
    rwa [coeff_expand_mul, coeff_expand_mul] at this
  refine ⟨⟨D, ⟨⟨f, fun x y => hinj ?_⟩, fun r x => hinj ?_⟩⟩, Θ, T, hΘ, h,
    fun x => Iff.rfl, fun x _ => hf x⟩
  · rw [map_add, ← hf, ← hf, ← hf, ← T.map_add]
    exact congrArg T (Subtype.ext (map_add Θ _ _))
  · change expand 2 two_ne_zero (f (r • x)) = expand 2 two_ne_zero (r * f x)
    rw [map_mul, ← hf, ← hf, ← smul_eq_mul, ← T.map_smul]
    exact congrArg T (Subtype.ext (hΘ.1 r x))

/-- At most one functional of each sign on `U_h`. -/
theorem uh_unique (h : UhB.IsTwistForm C hC w ε S) (h' : UhB.IsTwistForm C hC w ε S') :
    S = S' := by
  obtain ⟨Θ, T, hΘ, hT, hdom, hval⟩ := h
  obtain ⟨Θ', T', hΘ', hT', hdom', hval'⟩ := h'
  obtain rfl : Θ = Θ' := existsUnique_isScalarExtension.unique hΘ hΘ'
  obtain rfl : T = T' := unique hT hT'
  refine LinearPMap.ext (Submodule.ext fun x => (hdom x).trans (hdom' x).symm) fun x hx hx' => ?_
  obtain ⟨hTx, -⟩ := (hdom x).1 hx
  have e := (hval ⟨x, hx⟩ hTx).symm.trans (hval' ⟨x, hx'⟩ hTx)
  ext n
  have := congrArg (coeff (2 * n)) e
  rwa [coeff_expand_mul, coeff_expand_mul] at this

/-- The functionals on `U_h` along two longest reduced words are the same when `X_h` is. -/
theorem uh_isTwistForm_iff_of_isLongestWord {w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w')
    (h : UhSqrt.coreSubmodule ℂ C w = UhSqrt.coreSubmodule ℂ C w') :
    UhB.IsTwistForm C hC w ε S ↔ UhB.IsTwistForm C hC w' ε S := by
  simp only [UhB.IsTwistForm, isTwistForm_iff_of_isLongestWord hw hw' h]

/-- The values on `U_h` are the pairings on `X_h`, written in `h = X ^ 2`: an element of the
domain is sent into `X_h`, and a value `p(h)` of the functional is the value `p(X ^ 2)` of the
pairing. -/
theorem uh_apply (h : UhB.IsTwistForm C hC w ε S) (hT : UhSqrt.IsTwistForm C hC w ε T)
    {Θ : UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧)) →+* UhSqrt ℂ C} (hΘ : UhSqrt.IsScalarExtension C Θ)
    (x : S.domain) :
    ∃ hx : Θ x ∈ T.domain, T ⟨Θ x, hx⟩ = expand 2 two_ne_zero (S x) := by
  obtain ⟨Θ', T', hΘ', hT', hdom, hval⟩ := h
  obtain rfl : Θ = Θ' := existsUnique_isScalarExtension.unique hΘ hΘ'
  obtain rfl : T = T' := unique hT hT'
  obtain ⟨hx, -⟩ := (hdom x).1 x.2
  exact ⟨hx, hval x hx⟩

/-- For `𝔰𝔩₂` the functional on `U_h` is not defined at `E`. -/
theorem uh_E_notMem_domain [Subsingleton I] (h : UhB.IsTwistForm C hC w ε S) (i : I) :
    UhB.E ℂ C _ i ∉ S.domain := by
  obtain ⟨Θ, T, hΘ, hT, hdom, -⟩ := h
  intro hE
  obtain ⟨hx, -⟩ := (hdom _).1 hE
  rw [hΘ.2.1] at hx
  exact E_notMem_domain hT i hx

/-- For `𝔰𝔩₂` the functional on `U_h` is defined at `1` and is `1` there. -/
theorem uh_apply_one [Subsingleton I] (h : UhB.IsTwistForm C hC w ε S) :
    ∃ hx : (1 : UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧))) ∈ S.domain, S ⟨1, hx⟩ = 1 := by
  obtain ⟨Θ, T, hΘ, hT, hdom, hval⟩ := h
  have hx : Θ 1 ∈ T.domain := by rw [map_one]; exact one_mem_domain hT
  have hv : T ⟨Θ 1, hx⟩ = 1 :=
    (congrArg T (Subtype.ext (map_one Θ))).trans (apply_one hT)
  have h1 := (hdom 1).2 ⟨hx, 1, hv.trans (map_one _).symm⟩
  refine ⟨h1, ?_⟩
  have e := (hval ⟨1, h1⟩ hx).symm.trans hv
  ext n
  have := congrArg (coeff (2 * n)) e
  rw [coeff_expand_mul] at this
  rw [this, coeff_one, coeff_one]
  simp

/-- For `𝔰𝔩₂` no functional on `U_h` defined only at `0` is a twist form. -/
theorem not_uh_isTwistForm_of_bot [Subsingleton I] (hS : S.domain = ⊥) :
    ¬ UhB.IsTwistForm C hC w ε S := by
  intro h
  obtain ⟨hx, h1⟩ := uh_apply_one h
  have e : (⟨1, hx⟩ : S.domain) = 0 := Subtype.ext ((Submodule.mem_bot _).1 (hS ▸ hx))
  rw [e, S.map_zero] at h1
  exact zero_ne_one h1

/-- For `𝔰𝔩₂` no everywhere defined functional on `U_h` is a twist form. -/
theorem not_uh_isTwistForm_of_total [Subsingleton I] (hS : S.domain = ⊤) :
    ¬ UhB.IsTwistForm C hC w ε S :=
  fun h => uh_E_notMem_domain h hC.2.2.choose (hS ▸ Submodule.mem_top)

/-- The empty word gives no twist form on `U_h`. -/
theorem not_uh_isTwistForm_nil : ¬ UhB.IsTwistForm C hC [] ε S := fun ⟨_, _, _, hT, _⟩ =>
  not_isTwistForm_nil hT

end QuantumGroup.UhTwistFormSanity

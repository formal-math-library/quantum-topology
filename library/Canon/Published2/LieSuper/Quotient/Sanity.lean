import Canon.Published2.LieSuper.Quotient
import Canon.LieSuper.Basic.Sanity
import Canon.LieSuper.Classical
import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.SmallExamples
import Mathlib.Tactic

/-!
# Tests for quotients of Lie superalgebras
-/

namespace Published2.LieSuper.QuotientSanity

open LieSuperalgebraB LieSuperalgebraB.Sanity LieSuperalgebraB.Witness

section General

variable {R : Type*} {L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup L']
  [Module R L'] {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'} {I : Submodule R L}

/-- The bracket of two classes is the class of the bracket. -/
theorem quotient_bracket (hI : g.IsIdeal I) (x y : L) :
    (quotient g I hI).bracket (I.mkQ x) (I.mkQ y) = I.mkQ (g.bracket x y) := rfl

/-- The kernel of a homomorphism of Lie superalgebras is an ideal. -/
theorem isIdeal_ker (f : L →ₗ[R] L') (hp : ∀ i, ∀ x ∈ g.part i, f x ∈ g'.part i)
    (hb : ∀ x y, f (g.bracket x y) = g'.bracket (f x) (f y)) : g.IsIdeal (LinearMap.ker f) := by
  refine ⟨fun x hx => ?_, fun x y hy => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 (g.isCompl.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [LinearMap.mem_ker, map_add] at hx
    have h0 : f a = 0 := Submodule.disjoint_def.1 g'.isCompl.disjoint _ (hp 0 a ha)
      (eq_neg_of_add_eq_zero_left hx ▸ (g'.part 1).neg_mem (hp 1 b hb))
    rw [h0, zero_add] at hx
    exact Submodule.add_mem_sup ⟨h0, ha⟩ ⟨hx, hb⟩
  · rw [LinearMap.mem_ker] at hy ⊢
    rw [hb, hy, map_zero]

/-- The isomorphism theorem: the quotient by the kernel of a surjective homomorphism is isomorphic
to its target. -/
theorem quotient_ker_isIsomorphic (f : L →ₗ[R] L') (hf : Function.Surjective f)
    (hp : ∀ i, ∀ x ∈ g.part i, f x ∈ g'.part i)
    (hb : ∀ x y, f (g.bracket x y) = g'.bracket (f x) (f y)) :
    (quotient g (LinearMap.ker f) (isIdeal_ker f hp hb)).IsIsomorphic g' := by
  refine ⟨f.quotKerEquivOfSurjective hf, ?_, ?_⟩
  · rintro i _ ⟨x, hx, rfl⟩
    exact hp i x hx
  · intro x y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact hb x y

end General

/-- In the quotient of the rotation algebra by zero the bracket of the first two axes is the third
one. -/
theorem quotient_rotation (h : rotation.IsIdeal ⊥) :
    (quotient rotation ⊥ h).bracket (Submodule.mkQ ⊥ ![1, 0, 0]) (Submodule.mkQ ⊥ ![0, 1, 0]) =
      Submodule.mkQ ⊥ ![0, 0, 1] := by
  rw [quotient_bracket, rotation_bracket, cross_apply]
  simp

/-- The scalar matrices form an ideal of `gl(1|1)`. -/
theorem isIdeal_scalars : gl11.IsIdeal (Submodule.span ℚ {H}) := by
  refine ⟨?_, fun x y hy => ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_left ⟨Submodule.mem_span_singleton_self H, H_mem_even⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h : gl11.bracket x H = 0 := by
      rw [gl11_bracket_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H]
    rw [map_smul, h, smul_zero]
    exact Submodule.zero_mem _

/-- In the quotient of `gl(1|1)` by the scalar matrices the two odd matrix units have the bracket
zero, but the bracket is not zero. -/
theorem quotient_gl11 :
    (quotient gl11 _ isIdeal_scalars).bracket (Submodule.mkQ _ Qp) (Submodule.mkQ _ Qm) = 0 ∧
      (quotient gl11 _ isIdeal_scalars).bracket (Submodule.mkQ _ G) (Submodule.mkQ _ Qp) ≠ 0 := by
  rw [quotient_bracket, quotient_bracket, gl11_bracket_Qp_Qm, gl11_bracket_G_Qp]
  refine ⟨(Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self H), fun h => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  simpa [H, Qp] using congrFun (congrFun hc 1) 0

/-- The quotient of `sl(n|n)` by the scalar matrices is `psl(n|n)`. -/
theorem exists_isPsl_quotient {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {g : LieSuperalgebraB R L} {n : ℕ} (h : g.IsSl n n) :
    ∃ (I : Submodule R L) (hI : g.IsIdeal I), (quotient g I hI).IsPsl n := by
  obtain ⟨h1, h2, φ, hs, hk, hp, hb⟩ := h
  set Z := Submodule.span R {(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)} with hZ
  have h3 : ∀ x y : L, y ∈ (Z.comap (Submodule.subtype _)).map φ → g.bracket x y = 0 := by
    rintro x _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
    have hy' : (y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = c • 1 := hc.symm
    refine (hb x y 0 ?_).symm.trans (map_zero φ)
    simp only [hy', map_smul, LieSuper.superCommutator_one_right, smul_zero, Submodule.coe_zero]
  have h4 : Z ≤ Matrix.parityPart (blockParity (Fin n) (Fin n)) 0 := by
    rw [hZ, Submodule.span_singleton_le_iff_mem]
    exact SetLike.GradedOne.one_mem
  refine ⟨(Z.comap (Submodule.subtype _)).map φ, ⟨?_, fun x y hy => (h3 x y hy).symm ▸
    Submodule.zero_mem _⟩, h1, h2, Submodule.mkQ _ ∘ₗ φ, (Submodule.mkQ_surjective _).comp hs,
      fun x => ?_, fun i x hx => ⟨_, hp i x hx, rfl⟩, fun x y z hz => congrArg _ (hb x y z hz)⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_sup_left ⟨⟨y, hy, rfl⟩, hp 0 y (h4 hy)⟩
  · refine (Submodule.Quotient.mk_eq_zero _).trans ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    have h5 := (hk (y - x)).1 (by rw [map_sub, hyx, sub_self])
    rw [Submodule.mem_bot, Submodule.coe_sub, sub_eq_zero] at h5
    exact h5 ▸ hy

end Published2.LieSuper.QuotientSanity

import Canon.Lemmas.AdditionalLemmas.MaslovCocycle
import Canon.Lemmas.LinearAlgebra.MeyerSignatureValues
import Canon.Lemmas.Surface.MeyerFormSignature
import Canon.Topology.MappingClassGroup.MeyerCocycle

noncomputable section

section Helpers

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- A quadratic form vanishing identically has no positive definite subspace. -/
private lemma sigPos_eq_zero_of_forall_eq_zero_aux (Q : QuadraticForm ℝ M) (hQ : ∀ x, Q x = 0) :
    sigPos Q = 0 := by
  classical
  unfold sigPos
  refine Nat.eq_zero_of_le_zero (Finset.max'_le _ _ _ fun r hr => ?_)
  obtain ⟨-, V, rfl, hpos⟩ := Finset.mem_filter.1 hr
  have : Subsingleton V := ⟨fun a b => by
    by_contra hab
    have h := hpos (a - b) (sub_ne_zero.2 hab)
    rw [show (Q.restrict V) (a - b) = Q ((a - b : V) : M) from rfl, hQ] at h
    exact lt_irrefl 0 h⟩
  exact Module.finrank_zero_of_subsingleton.le

/-- A quadratic form taking no positive value has no positive definite subspace. -/
private lemma sigPos_eq_zero_of_forall_nonpos_aux (Q : QuadraticForm ℝ M) (hQ : ∀ x, Q x ≤ 0) :
    sigPos Q = 0 := by
  classical
  unfold sigPos
  refine Nat.eq_zero_of_le_zero (Finset.max'_le _ _ _ fun r hr => ?_)
  obtain ⟨-, V, rfl, hpos⟩ := Finset.mem_filter.1 hr
  have : Subsingleton V := ⟨fun a b => by
    by_contra hab
    have h := hpos (a - b) (sub_ne_zero.2 hab)
    exact not_lt.2 (hQ ((a - b : V) : M)) h⟩
  exact Module.finrank_zero_of_subsingleton.le

/-- Wall's index vanishes when `ω(a, b) = 0` for all `a ∈ A`, `b ∈ B` with `a + b ∈ C`. -/
private lemma wallIndex_eq_zero_of_aux {ω : LinearMap.BilinForm ℝ M}
    {A B C : Submodule ℝ M} (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C → ω a b = 0) :
    ω.wallIndex A B C = 0 := by
  unfold LinearMap.BilinForm.wallIndex
  dsimp only
  rw [sigNeg, sigPos_eq_zero_of_forall_eq_zero_aux _ fun p => h _ p.1.1.2 _ p.1.2.2 p.2,
    sigPos_eq_zero_of_forall_eq_zero_aux _ fun p => by
      show -(ω _ _) = 0
      exact neg_eq_zero.2 (h _ p.1.1.2 _ p.1.2.2 p.2)]
  rfl

/-- The first isomorphism theorem sends `f x` back to the class of `x`. -/
private lemma quotKerEquivOfSurjective_symm_apply_aux {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] (f : M₁ →ₗ[R] M₂)
    (hf : Function.Surjective f) (x : M₁) :
    (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).2 (f.quotKerEquivOfSurjective_apply_mk hf x).symm

/-- `quotKerEquivOfSurjective_symm_apply_aux` for the underlying linear map of the inverse. -/
private lemma quotKerEquivOfSurjective_symm_coe_apply_aux {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] (f : M₁ →ₗ[R] M₂)
    (hf : Function.Surjective f) (x : M₁) :
    ((f.quotKerEquivOfSurjective hf).symm : M₂ →ₗ[R] M₁ ⧸ LinearMap.ker f) (f x) =
      Submodule.Quotient.mk x :=
  quotKerEquivOfSurjective_symm_apply_aux f hf x

end Helpers

namespace MeyerCocycleSanity

/-- The standard symplectic form `ω(x, y) = x₀ y₁ - x₁ y₀` on `ℝ²`, with `ω(e₀, e₁) = 1`. -/
def ω₀ : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1) -
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0)

/-- `ω(x, y) = x₀ y₁ - x₁ y₀`. -/
lemma ω₀_apply (x y : Fin 2 → ℝ) : ω₀ x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- Every line of `ℝ²` is isotropic for `ω₀`. -/
lemma isotropic_span (v : Fin 2 → ℝ) : ∀ x ∈ ℝ ∙ v, ∀ y ∈ ℝ ∙ v, ω₀ x y = 0 := by
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  simp only [ω₀_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The solution `e₀ + e₁ - (e₀ + e₁) = 0` of the triple relation for `⟨e₀⟩, ⟨e₁⟩, ⟨e₀ + e₁⟩`. -/
def p₀ : (ℝ ∙ (Pi.single 0 1 : Fin 2 → ℝ)).tripleRelation (ℝ ∙ Pi.single 1 1)
    (ℝ ∙ (Pi.single 0 1 + Pi.single 1 1)) :=
  ⟨(⟨_, Submodule.mem_span_singleton_self _⟩, ⟨_, Submodule.mem_span_singleton_self _⟩),
    Submodule.mem_span_singleton_self _⟩

/-- `e₀ ∈ ⟨e₀⟩ ∩ (⟨e₁⟩ + ⟨e₀ + e₁⟩)`. -/
lemma e₀_mem : (Pi.single 0 1 : Fin 2 → ℝ) ∈ (ℝ ∙ (Pi.single 0 1 : Fin 2 → ℝ)) ⊓
    ((ℝ ∙ Pi.single 1 1) ⊔ (ℝ ∙ (Pi.single 0 1 + Pi.single 1 1))) :=
  Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self _, Submodule.mem_sup.2
    ⟨-Pi.single 1 1, Submodule.neg_mem _ (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_span_singleton_self _, by abel⟩⟩

/-- The shear `(x, y) ↦ (x - y, y)`, symplectic for `ω₀`. -/
def shearF : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v 0 - v 1, v 1]
  invFun v := ![v 0 + v 1, v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [add_sub_add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp [mul_sub]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The shear `(x, y) ↦ (x, y - x)`, symplectic for `ω₀`. -/
def shearG : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v 0, v 1 - v 0]
  invFun v := ![v 0, v 1 + v 0]
  map_add' v w := by ext i; fin_cases i <;> simp [add_sub_add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp [mul_sub]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- `f(x, y) = (x - y, y)`. -/
lemma shearF_apply (v : Fin 2 → ℝ) : shearF v = ![v 0 - v 1, v 1] := rfl

/-- `g(x, y) = (x, y - x)`. -/
lemma shearG_apply (v : Fin 2 → ℝ) : shearG v = ![v 0, v 1 - v 0] := rfl

/-- Wall's index `σ(⟨e₀⟩, ⟨e₁⟩, ⟨e₀ + e₁⟩) = +1` for `ω₀` (its form is `s ↦ s²` on the line of
solutions `s (e₀, e₁)`). -/
lemma wallIndex_std :
    ω₀.wallIndex (ℝ ∙ Pi.single 0 1) (ℝ ∙ Pi.single 1 1)
      (ℝ ∙ (Pi.single 0 1 + Pi.single 1 1)) = 1 := by
  unfold LinearMap.BilinForm.wallIndex
  dsimp only
  rw [sigNeg]
  set A : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ Pi.single 0 1
  set B : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ Pi.single 1 1
  set C : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ (Pi.single 0 1 + Pi.single 1 1)
  set P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
  set Q := LinearMap.BilinMap.toQuadraticMap (ω₀.compl₁₂
    (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype) (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype))
  have hA : Pi.single 0 1 ∈ A := Submodule.mem_span_singleton_self _
  have hB : Pi.single 1 1 ∈ B := Submodule.mem_span_singleton_self _
  let q₀ : P := ⟨(⟨_, hA⟩, ⟨_, hB⟩), Submodule.mem_span_singleton_self _⟩
  have key : ∀ p : P, ∃ s : ℝ, p = s • q₀ := by
    rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (show s • Pi.single 0 1 + t • Pi.single 1 1 ∈ C
      from hab)
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp at h0 h1
    refine ⟨s, ?_⟩
    ext i <;> fin_cases i <;> simp [q₀, ← h0, h1]
  have hQ : ∀ s : ℝ, Q (s • q₀) = s * s := fun s => by
    simp [Q, q₀, ω₀_apply, LinearMap.BilinMap.toQuadraticMap_apply]
  have hq₀ : q₀ ≠ 0 := fun h => by
    have := congrArg (fun p : P => ((p : A × B).1 : Fin 2 → ℝ) 0) h
    simp [q₀] at this
  have : Module.Free ℝ P := Module.Free.of_divisionRing ℝ P
  have hrank : Module.finrank ℝ P = 1 :=
    finrank_eq_one_iff'.2 ⟨q₀, hq₀, fun w => let ⟨s, hs⟩ := key w; ⟨s, hs.symm⟩⟩
  have hpos : sigPos (R := ℝ) (M := P) Q = 1 := by
    have h1 := sigPos_le_finrank (R := ℝ) (M := P) Q
    refine le_antisymm (h1.trans hrank.le) ?_
    have : (Q.restrict (⊤ : Submodule ℝ P)).PosDef := by
      intro x hx
      obtain ⟨p, hp⟩ := x
      obtain ⟨s, rfl⟩ := key p
      have hs : s ≠ 0 := by rintro rfl; exact hx (by simp)
      show 0 < Q (s • q₀)
      rw [hQ]; exact mul_self_pos.2 hs
    simpa [finrank_top, hrank] using le_sigPos_of_posDef (R := ℝ) (M := P) Q this
  rw [hpos, sigPos_eq_zero_of_forall_nonpos_aux _ fun p => ?_]
  · rfl
  obtain ⟨s, rfl⟩ := key p
  show -(Q (s • q₀)) ≤ 0
  rw [hQ]; linarith [mul_self_nonneg s]

end MeyerCocycleSanity

section Tests

open MeyerCocycleSanity

/-- `U(A, B, B) = 0`: with `B = C` the numerator `A ∩ (B + B) = A ∩ B` lies in the denominator. -/
theorem Submodule.tripleQuotient_subsingleton_of_eq {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] (A B : Submodule R W) : Subsingleton (A.TripleQuotient B B) := by
  rw [Submodule.Quotient.subsingleton_iff]
  exact Submodule.comap_subtype_eq_top.2 (by simp)

/-- `U(A, B, C) = 0` when `A ⊆ C` (then `A ∩ C = A` is in the denominator). -/
theorem Submodule.tripleQuotient_subsingleton_of_le_right {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] {A C : Submodule R W} (B : Submodule R W) (h : A ≤ C) :
    Subsingleton (A.TripleQuotient B C) := by
  rw [Submodule.Quotient.subsingleton_iff]
  exact Submodule.comap_subtype_eq_top.2 (inf_le_left.trans (le_sup_of_le_right (le_inf le_rfl h)))

/-- Walker's formula: `ψ([a], [a']) = ω(a, b')` for solutions `a + b + c = 0 = a' + b' + c'`. -/
theorem LinearMap.BilinForm.tripleForm_apply {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] (ω : LinearMap.BilinForm R W) {A B C : Submodule R W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) (p q : A.tripleRelation B C) :
    ω.tripleForm hA hB hC (A.tripleRelationToQuotient B C p) (A.tripleRelationToQuotient B C q) =
      ω ((p : A × B).1 : W) ((q : A × B).2 : W) := by
  unfold LinearMap.BilinForm.tripleForm
  dsimp only
  rw [LinearMap.compl₁₂_apply, quotKerEquivOfSurjective_symm_coe_apply_aux,
    quotKerEquivOfSurjective_symm_coe_apply_aux, LinearMap.liftQ₂_mk]
  rfl

/-- `ψ([e₀], [e₀]) = ω(e₀, e₁) = 1` for the lines `⟨e₀⟩, ⟨e₁⟩, ⟨e₀ + e₁⟩` of `(ℝ², ω₀)`. -/
theorem LinearMap.BilinForm.tripleForm_std :
    ω₀.tripleForm (isotropic_span _) (isotropic_span _) (isotropic_span _)
      (Submodule.Quotient.mk ⟨_, e₀_mem⟩) (Submodule.Quotient.mk ⟨_, e₀_mem⟩) = 1 := by
  change ω₀.tripleForm _ _ _ (Submodule.tripleRelationToQuotient _ _ _ p₀)
    (Submodule.tripleRelationToQuotient _ _ _ p₀) = 1
  rw [LinearMap.BilinForm.tripleForm_apply]
  simp [p₀, ω₀_apply]

/-- `U(⟨e₀⟩, ⟨e₁⟩, ⟨e₀ + e₁⟩) ≠ 0` in `ℝ²`: three pairwise transverse lines. -/
theorem Submodule.tripleQuotient_nontrivial_std :
    Nontrivial ((ℝ ∙ (Pi.single 0 1 : Fin 2 → ℝ)).TripleQuotient (ℝ ∙ Pi.single 1 1)
      (ℝ ∙ (Pi.single 0 1 + Pi.single 1 1))) :=
  ⟨⟨Submodule.Quotient.mk ⟨_, e₀_mem⟩, 0, fun h => by
    have := LinearMap.BilinForm.tripleForm_std
    rw [h, map_zero] at this
    exact zero_ne_one this⟩⟩

/-- Normalisation `c(1, g) = σ(g L, L, L) = 0` for `L` isotropic. -/
theorem MeyerCocycleSanity.maslovCocycle_one_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) {L : Submodule ℝ V} (hL : ∀ x ∈ L, ∀ y ∈ L, ω x y = 0)
    (g : Module.End ℝ V) : AdditionalLemmas.maslovCocycle ω L 1 g = 0 := by
  unfold AdditionalLemmas.maslovCocycle
  rw [one_mul, Module.End.one_eq_id, Submodule.map_id]
  exact wallIndex_eq_zero_of_aux fun a _ b hb hab => hL a (by simpa using L.sub_mem hab hb) b hb

set_option linter.deprecated false in
/-- The normalisation, under another name. -/
theorem LinearMap.BilinForm.meyerCocycle_one_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) {L : Submodule ℝ V} (hL : ∀ x ∈ L, ∀ y ∈ L, ω x y = 0)
    (g : Module.End ℝ V) : ω.meyerCocycle L 1 g = 0 :=
  MeyerCocycleSanity.maslovCocycle_one_left ω hL g

/-- `c(f, g) = +1` for `L = ⟨e₀ + e₁⟩` and the shears `f(x, y) = (x - y, y)`, `g(x, y) = (x, y - x)`
of `(ℝ², ω₀)`: `(f g) L = ⟨e₀⟩` and `f L = ⟨e₁⟩`. -/
theorem MeyerCocycleSanity.maslovCocycle_std :
    AdditionalLemmas.maslovCocycle ω₀ (ℝ ∙ (Pi.single 0 1 + Pi.single 1 1)) shearF.toLinearMap
      shearG.toLinearMap = 1 := by
  have h₁ : shearF (shearG (Pi.single 0 1 + Pi.single 1 1)) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [shearF_apply, shearG_apply]
  have h₂ : shearF (Pi.single 0 1 + Pi.single 1 1) = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [shearF_apply]
  unfold AdditionalLemmas.maslovCocycle
  rw [Submodule.map_span, Submodule.map_span, Set.image_singleton, Set.image_singleton]
  show ω₀.wallIndex (ℝ ∙ shearF (shearG (Pi.single 0 1 + Pi.single 1 1)))
    (ℝ ∙ shearF (Pi.single 0 1 + Pi.single 1 1)) _ = 1
  rw [h₁, h₂]
  exact wallIndex_std

/-- On an extended surface `Y`, the Maslov cocycle of the actions
`f_*, g_*` on `H₁(Y; ℝ)` is the Shale–Weil cocycle:
`ExtendedSurface.shaleWeilCocycle Y f g = maslovCocycle Y.form Y.lagrangian f_* g_*`. -/
theorem ExtendedSurface.shaleWeilCocycle_eq_maslovCocycle (Y : ExtendedSurface)
    (f g : ExtendedSurface.MappingClass Y Y) :
    ExtendedSurface.shaleWeilCocycle Y f g =
      AdditionalLemmas.maslovCocycle Y.form Y.lagrangian f.homologyMap g.homologyMap := by
  have h : (g.trans f).homologyMap = f.homologyMap ∘ₗ g.homologyMap := by
    conv_rhs => rw [← Quot.out_eq f, ← Quot.out_eq g]
    exact realH1MapHomeomorph_trans _ _
  unfold ExtendedSurface.shaleWeilCocycle AdditionalLemmas.maslovCocycle
  rw [h, Module.End.mul_eq_comp]

end Tests

namespace MeyerCocycleSanity

/-- Pulling a quadratic form back along a linear map cannot raise its positive index: a positive
definite subspace of `Q ∘ f` meets `ker f` trivially, so `f` carries it onto one of `Q`. -/
theorem sigPos_comp_le {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [FiniteDimensional ℝ M] [FiniteDimensional ℝ N] (Q : QuadraticForm ℝ N)
    (f : M →ₗ[ℝ] N) : sigPos (Q.comp f) ≤ sigPos Q := by
  obtain ⟨S, hS, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
  have hinj : Function.Injective (f.domRestrict S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have h := hpos x hne
    have e : (Q.comp f).restrict S x = Q (f.domRestrict S x) := rfl
    rw [e, hx, map_zero] at h
    exact lt_irrefl 0 h
  have hT : (Q.restrict (LinearMap.range (f.domRestrict S))).PosDef := by
    rintro ⟨y, x, rfl⟩ hy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hy (Subtype.ext (map_zero _))
    exact hpos x hx
  calc sigPos (Q.comp f) = Module.finrank ℝ S := hS.symm
    _ = Module.finrank ℝ (LinearMap.range (f.domRestrict S)) :=
      (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ sigPos Q := le_sigPos_of_posDef Q hT

/-- Pulling a quadratic form back along a surjective linear map keeps its positive index. -/
theorem sigPos_comp_of_surjective {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [FiniteDimensional ℝ M] [FiniteDimensional ℝ N] (Q : QuadraticForm ℝ N)
    {f : M →ₗ[ℝ] N} (hf : Function.Surjective f) : sigPos (Q.comp f) = sigPos Q := by
  refine le_antisymm (sigPos_comp_le Q f) ?_
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have e : (Q.comp f).comp g = Q := QuadraticMap.ext fun x => by
    show Q (f (g x)) = Q x
    rw [← LinearMap.comp_apply f g, hg, LinearMap.id_apply]
  calc sigPos Q = sigPos ((Q.comp f).comp g) := by rw [e]
    _ ≤ sigPos (Q.comp f) := sigPos_comp_le _ g

/-- Pulling a quadratic form back along a surjective linear map keeps its negative index. -/
theorem sigNeg_comp_of_surjective {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [FiniteDimensional ℝ M] [FiniteDimensional ℝ N] (Q : QuadraticForm ℝ N)
    {f : M →ₗ[ℝ] N} (hf : Function.Surjective f) : sigNeg (Q.comp f) = sigNeg Q := by
  have e : -(Q.comp f) = (-Q).comp f := QuadraticMap.ext fun _ => rfl
  rw [← sigPos_neg, ← sigPos_neg, e, sigPos_comp_of_surjective _ hf]

end MeyerCocycleSanity

namespace MeyerCocycleSanity

/-- Agreement of `LinearMap.BilinForm.wallIndex` with Walker's definition (§18): for `W`
finite-dimensional and `A, B, C` isotropic for `ω`, the index `σ(A, B, C)` defined on the
solution space `{(a, b) ∈ A × B | a + b ∈ C}` is the signature `sigPos ψ - sigNeg ψ` of Walker's
form `ψ([a], [a']) = ω(a, b')` on `U = A ∩ (B + C) / ((A ∩ B) + (A ∩ C))`: the solution-space form
is `ψ` pulled back along the surjection `(a, b) ↦ [a]`.
Catalogue: qt-def-wall-s-triple-index. -/
theorem wallIndex_eq_sign_tripleForm {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (ω : LinearMap.BilinForm ℝ W) {A B C : Submodule ℝ W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    ω.wallIndex A B C =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (ω.tripleForm hA hB hC)) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap (ω.tripleForm hA hB hC)) := by
  have hπ : Function.Surjective (A.tripleRelationToQuotient B C) := fun u => by
    induction u using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 x.2).2
      refine ⟨⟨(⟨x, (Submodule.mem_inf.1 x.2).1⟩, ⟨-b, B.neg_mem hb⟩), ?_⟩, rfl⟩
      show (x : W) + -b ∈ C
      rwa [← hbc, add_neg_cancel_comm]
  set P := A.tripleRelation B C
  have e : LinearMap.BilinMap.toQuadraticMap
      (ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
        (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype)) =
      (LinearMap.BilinMap.toQuadraticMap (ω.tripleForm hA hB hC)).comp
        (A.tripleRelationToQuotient B C) :=
    QuadraticMap.ext fun p => (LinearMap.BilinForm.tripleForm_apply ω hA hB hC p p).symm
  calc ω.wallIndex A B C =
      (sigPos (LinearMap.BilinMap.toQuadraticMap
        (ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
          (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          (ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
            (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype))) := rfl
    _ = _ := by rw [e, sigPos_comp_of_surjective _ hπ, sigNeg_comp_of_surjective _ hπ]

end MeyerCocycleSanity

/-!
### The cocycle of Meyer's paper

`Matrix.meyerSignature A B` is the signature `τ(A, B)` of Meyer's paper, in which no lagrangian
enters.
-/

namespace MeyerCocycleSanity

open Matrix

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The Maslov cocycle of a lagrangian `L` and Meyer's signature stand for opposite classes: their
sum is the coboundary of a function `m` on the symplectic group. -/
theorem maslovCocycle_add_meyerSignature {L : Submodule ℝ (l ⊕ l → ℝ)}
    (hL : (meyerSymplecticForm l).IsLagrangianB L) :
    ∃ m : symplecticGroup l ℝ → ℤ, ∀ A B : symplecticGroup l ℝ,
      AdditionalLemmas.maslovCocycle (meyerSymplecticForm l) L
          (Matrix.toLin' (A : Matrix (l ⊕ l) (l ⊕ l) ℝ))
          (Matrix.toLin' (B : Matrix (l ⊕ l) (l ⊕ l) ℝ)) + meyerSignature A B =
        m A + m B - m (A * B) := by
  have h : ∀ A : symplecticGroup l ℝ, ∀ x y, meyerSymplecticForm l
      (linearEquivHom _ (symplecticToGL l A) x) (linearEquivHom _ (symplecticToGL l A) y) =
        meyerSymplecticForm l x y := fun A x y => by
    rw [linearEquivHom_apply, linearEquivHom_apply]
    exact meyerSymplecticForm_mulVec (SymplecticGroup.mem_iff'.1 A.2) x y
  refine ⟨fun A => FloerTheory.AbsoluteGrading.graphDefect (meyerSymplecticForm l) L
    (linearEquivHom _ (symplecticToGL l A)), fun A B => ?_⟩
  have e := AdditionalLemmas.maslovCocycle_add_meyerFormSig meyerSymplecticForm_isAlt
    meyerSymplecticForm_nondegenerate hL (h A) (h B)
  rw [← map_mul, ← map_mul] at e
  rw [meyerSignature_eq_meyerFormSig]
  exact e

/-- At two equal positive shears the two cocycles differ, whatever the subspace `L` on which the form
vanishes: that of `L` is at most `0`, and Meyer's signature is the genus. -/
theorem maslovCocycle_lt_meyerSignature [Nonempty l] {L : Submodule ℝ (l ⊕ l → ℝ)}
    (hL : ∀ x ∈ L, ∀ y ∈ L, meyerSymplecticForm l x y = 0) :
    AdditionalLemmas.maslovCocycle (meyerSymplecticForm l) L
        (Matrix.toLin' (symplecticShearElem l 1 : Matrix (l ⊕ l) (l ⊕ l) ℝ))
        (Matrix.toLin' (symplecticShearElem l 1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)) <
      meyerSignature (symplecticShearElem l 1) (symplecticShearElem l 1) := by
  set f := Matrix.toLin' (symplecticShearElem l 1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)
  have hf : ∀ x i, f x (.inl i) = x (.inl i) + x (.inr i) ∧ f x (.inr i) = x (.inr i) :=
    fun x i => by
      have e : f x = (symplecticShear l 1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ x := rfl
      rw [e, symplecticShear_mulVec]
      simp
  have hω : ∀ x y, meyerSymplecticForm l x y =
      ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := toBilin'_neg_J_apply
  -- on the solutions `f f u + f v ∈ L` the form is half of minus a sum of squares
  have key : ∀ a ∈ L.map (f * f), ∀ b ∈ L.map f, a + b ∈ L → meyerSymplecticForm l a b ≤ 0 := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have h₁ := hL u hu v hv
    have h₂ := hL _ huv v hv
    have h₃ : 0 ≤ ∑ i, v (.inr i) * v (.inr i) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have e : 2 * meyerSymplecticForm l ((f * f) u) (f v) = meyerSymplecticForm l u v +
        meyerSymplecticForm l ((f * f) u + f v) v - ∑ i, v (.inr i) * v (.inr i) := by
      rw [hω, hω, hω, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.End.mul_apply]
      simp only [Pi.add_apply, (hf _ i).1, (hf _ i).2]
      ring
    linarith
  rw [meyerSignature_symplecticShear_self l one_ne_zero, sign_one, SignType.coe_one, one_mul]
  unfold AdditionalLemmas.maslovCocycle LinearMap.BilinForm.wallIndex
  dsimp only
  rw [sigPos_eq_zero_of_forall_nonpos_aux _ fun p => key _ p.1.1.2 _ p.1.2.2 p.2]
  have := Fintype.card_pos (α := l)
  omega

end MeyerCocycleSanity

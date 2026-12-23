import Canon.Other.Proofs.QuantumGroup.IntegralRepresentation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BraidingTriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.HighestWeight
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Localization.Submodule

/-!
# Idempotents of integral representations cutting out simple summands

Over the fraction field of `ℤ[T, T⁻¹]` a highest weight vector of an integral representation
generates a simple summand. Clearing denominators gives an endomorphism of the integral
representation that is idempotent up to a scalar and has that summand as image.

## Main definitions

* `Canon.RepQFd.extension`: the extension of a representation to the fraction field.
* `Canon.RepQFd.IsColour`: an endomorphism is, up to a scalar, the projection on a simple summand.

## Main statements

* `Canon.RepQFd.exists_isColour`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory

noncomputable section

namespace Canon.RepQFd

open WeightRepresentation

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X} {d : ℕ}

/-- The extension of a representation to the field of fractions. -/
abbrev extension (V : RepQFd R d) :
    WeightRepresentation R
      (baseParameter (FractionRing ℤ[T;T⁻¹]) (rootVariable ^ d : ℤ[T;T⁻¹]ˣ)) :=
  V.obj.baseChange (FractionRing ℤ[T;T⁻¹])

/-- The field of fractions of the coefficients has characteristic zero. -/
instance charZero_fractionRing : CharZero (FractionRing ℤ[T;T⁻¹]) :=
  charZero_of_injective_ringHom
    (f := (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp LaurentPolynomial.C)
    ((IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp fun a b h => by
      simpa using congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h)

/-- No positive power of the parameter is one. -/
theorem extension_parameter_pow_ne_one (hd : 0 < d) (n : ℕ) (hn : 0 < n) :
    baseParameter (FractionRing ℤ[T;T⁻¹]) (rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^ n ≠ 1 := by
  intro h
  have h' : ((rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^ n : ℤ[T;T⁻¹]ˣ).val = 1 :=
    IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (by
      have := congrArg Units.val h
      simpa [baseParameter] using this)
  rw [← pow_mul, Units.val_pow_eq_pow_val, rootVariable, IsUnit.unit_spec,
    LaurentPolynomial.T_pow] at h'
  have := congrArg LaurentPolynomial.degree h'
  rw [LaurentPolynomial.degree_T] at this
  have h0 : (((d * n : ℕ) : ℤ) * 1 : WithBot ℤ) = (0 : ℤ) := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T] at this
    exact_mod_cast this
  have : ((d * n : ℕ) : ℤ) * 1 = 0 := by exact_mod_cast h0
  simp [hd.ne', hn.ne'] at this

/-- `e` is, up to the scalar `r`, the projection of `V` on a summand that a vector `w₀` of weight
`μ`, killed by every `E i`, generates under the `F i`, and whose weight space at `μ` is its line. -/
structure IsColour (V : RepQFd R d) (e : V ⟶ V) (r : ℤ[T;T⁻¹]) (μ : X) (w₀ : V.obj.space) :
    Prop where
  scalar_ne_zero : r ≠ 0
  comp_self : e ≫ e = r • e
  ne_zero : w₀ ≠ 0
  mem : w₀ ∈ V.obj.weightSpace μ
  E_eq_zero : ∀ i, V.obj.E i w₀ = 0
  apply_vec : e.hom.toLinearMap w₀ = r • w₀
  generated : V.obj.IsGeneratedUnderF w₀ (LinearMap.range e.hom.toLinearMap)
  line : ∀ x ∈ V.obj.weightSpace μ,
    ∃ s t : ℤ[T;T⁻¹], s ≠ 0 ∧ s • e.hom.toLinearMap x = t • w₀

/-- The vectors sent into a submodule, up to a non-zero denominator, by `1 ⊗ -`, form a saturated
submodule; so a generated set is reached by saturated submodules. -/
theorem exists_smul_tmul_mem {V : RepQFd R d} (U : Submodule ℤ[T;T⁻¹] V.obj.space)
    {x : FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] V.obj.space}
    (hx : x ∈ Submodule.span (FractionRing ℤ[T;T⁻¹])
      ((fun v => (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] v) '' U)) :
    ∃ c : ℤ[T;T⁻¹], c ≠ 0 ∧ ∃ u ∈ U,
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c • x = 1 ⊗ₜ u := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨1, one_ne_zero, u, hu, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, U.zero_mem, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc, u, hu, hcy⟩ := hy
    obtain ⟨c', hc', u', hu', hcz⟩ := hz
    refine ⟨c * c', mul_ne_zero hc hc', c' • u + c • u',
      U.add_mem (U.smul_mem _ hu) (U.smul_mem _ hu'), ?_⟩
    rw [smul_add, map_mul, mul_comm (algebraMap _ _ c), mul_smul, hcy, ← mul_comm
      (algebraMap _ _ c),
      mul_smul, hcz, TensorProduct.tmul_add, algebraMap_smul, algebraMap_smul,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  | smul a y _ hy =>
    obtain ⟨c, hc, u, hu, hcy⟩ := hy
    obtain ⟨⟨n, m⟩, hnm⟩ := IsLocalization.surj (nonZeroDivisors ℤ[T;T⁻¹]) a
    refine ⟨c * m, mul_ne_zero hc (nonZeroDivisors.ne_zero m.2), n • u, U.smul_mem _ hu, ?_⟩
    rw [TensorProduct.tmul_smul, ← hcy, ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) n, smul_smul,
      smul_smul, ← hnm, map_mul]
    ring_nf

/-- A vector of an extension has a multiple coming from the representation. -/
theorem exists_smul_eq_tmul {V : RepQFd R d}
    (x : FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] V.obj.space) :
    ∃ c : ℤ[T;T⁻¹], c ≠ 0 ∧ ∃ v : V.obj.space,
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c • x = 1 ⊗ₜ v := by
  obtain ⟨c, hc, u, -, h⟩ := exists_smul_tmul_mem (V := V) ⊤ (x := x) (by
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a v =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, trivial, rfl⟩)
    | add a b ha hb => exact Submodule.add_mem _ ha hb)
  exact ⟨c, hc, u, h⟩

/-- A vector is of a weight if its image in the extension is. -/
theorem mem_weightSpace_of_tmul {V : RepQFd R d} {μ : X} {v : V.obj.space}
    (h : (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] v ∈ (extension V).weightSpace μ) :
    v ∈ V.obj.weightSpace μ := by
  have e : V.obj.weightProj μ v = v := tmul_one_injective (K := FractionRing ℤ[T;T⁻¹]) (by
    change (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] V.obj.weightProj μ v = 1 ⊗ₜ v
    rw [← LinearMap.baseChange_tmul (V.obj.weightProj μ) 1 v, V.obj.baseChange_weightProj _ h,
      if_pos rfl])
  rw [← e]
  exact V.obj.weightProj_mem μ v

/-- Every highest weight vector of an extension generates a summand cut out, up to a scalar, by an
endomorphism of the representation. -/
theorem exists_isColour (hD : D.IsFiniteType) (hd : 0 < d) {V : RepQFd R d}
    (h : (extension V).HighestVector) :
    ∃ (e : V ⟶ V) (r : ℤ[T;T⁻¹]) (w₀ : V.obj.space) (p : extension V ⟶ h.rep),
      IsColour V e r h.weight w₀ ∧ h.generated.incl ≫ p = 𝟙 _ ∧
        mapBaseChange (FractionRing ℤ[T;T⁻¹]) e.hom =
          algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) r • (p ≫ h.generated.incl) := by
  have hq := extension_parameter_pow_ne_one hd
  have inj := tmul_one_injective (K := FractionRing ℤ[T;T⁻¹]) (V := V.obj)
  obtain ⟨p, hp⟩ := h.generated.exists_leftInverse_incl hD hq
  obtain ⟨r, hr, g, hg⟩ := exists_smul_eq_mapBaseChange (p ≫ h.generated.incl)
  obtain ⟨c, hc, w₀, hw₀⟩ := exists_smul_eq_tmul h.vec
  have hrK : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) r ≠ 0 := by
    simpa using hr
  have hcK : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c ≠ 0 := by simpa using hc
  have hid : ∀ x (hx : x ∈ h.generated.toSubmodule),
      h.generated.incl.toLinearMap (p.toLinearMap x) = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun (congrArg Hom.toLinearMap hp) ⟨x, hx⟩)
  have hge : ∀ v : V.obj.space, (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] g.toLinearMap v =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) r •
        h.generated.incl.toLinearMap (p.toLinearMap (1 ⊗ₜ v)) := fun v =>
    (LinearMap.congr_fun (congrArg Hom.toLinearMap hg) (1 ⊗ₜ v)).symm
  have hF : ∀ i (v : V.obj.space), (extension V).F i
      ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] v) = 1 ⊗ₜ V.obj.F i v := fun i v =>
    LinearMap.baseChange_tmul _ _ _
  refine ⟨⟨g⟩, r, w₀, p, ⟨hr, InducedCategory.hom_ext (hom_ext (LinearMap.ext fun v => inj ?_)),
    fun h0 => ?_, mem_weightSpace_of_tmul (hw₀ ▸ Submodule.smul_mem _ _ h.mem), fun i => inj ?_,
    inj ?_, fun U h0 hFU hU => ?_, fun x hx => ?_⟩, hp, hg.symm⟩
  · change (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] g.toLinearMap (g.toLinearMap v) =
      1 ⊗ₜ (r • g.toLinearMap v)
    have hmem : h.generated.incl.toLinearMap (p.toLinearMap ((1 : FractionRing ℤ[T;T⁻¹])
        ⊗ₜ[ℤ[T;T⁻¹]] v)) ∈ h.generated.toSubmodule := (p.toLinearMap _).2
    rw [hge, hge, map_smul, map_smul, hid _ hmem, TensorProduct.tmul_smul, ← algebraMap_smul
      (FractionRing ℤ[T;T⁻¹]) r ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] g.toLinearMap v), hge]
  · rw [h0, TensorProduct.tmul_zero] at hw₀
    exact h.ne_zero ((smul_eq_zero.1 hw₀).resolve_left hcK)
  · change (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] V.obj.E i w₀ = 1 ⊗ₜ (0 : V.obj.space)
    rw [← LinearMap.baseChange_tmul (V.obj.E i) 1 w₀, ← hw₀, map_smul, TensorProduct.tmul_zero,
      show (V.obj.E i).baseChange (FractionRing ℤ[T;T⁻¹]) h.vec = 0 from h.E_eq_zero i, smul_zero]
  · change (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] g.toLinearMap w₀ = 1 ⊗ₜ (r • w₀)
    rw [hge, ← hw₀, map_smul, map_smul, hid h.vec (h.wordVector_mem_wordSpan []),
      TensorProduct.tmul_smul, ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) r, ← hw₀]
  · set Y := Submodule.span (FractionRing ℤ[T;T⁻¹])
      ((fun v => (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] v) '' (U : Set V.obj.space)) with hY
    have hYF : ∀ i y, y ∈ Y → (extension V).F i y ∈ Y := fun i y hy => by
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u, hu, rfl⟩ := hz
        rw [hF]
        exact Submodule.subset_span ⟨_, hFU i u hu, rfl⟩
      | zero => rw [map_zero]; exact Y.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact Y.add_mem ha hb
      | smul a z _ hz => rw [map_smul]; exact Y.smul_mem _ hz
    have hle : h.generated.toSubmodule ≤ Y := Submodule.span_le.2 (by
      rintro _ ⟨w, rfl⟩
      induction w with
      | nil =>
        refine (Submodule.smul_mem_iff _ hcK).1 ?_
        change algebraMap _ _ c • h.vec ∈ Y
        rw [hw₀]
        exact Submodule.subset_span ⟨w₀, h0, rfl⟩
      | cons i w ih => exact hYF i _ ih)
    rintro _ ⟨v, rfl⟩
    have hv : (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] g.toLinearMap v ∈ Y := by
      rw [hge]
      exact Y.smul_mem _ (hle (p.toLinearMap _).2)
    obtain ⟨s, hs, u, hu, hsu⟩ := exists_smul_tmul_mem U hv
    rw [algebraMap_smul, ← TensorProduct.tmul_smul] at hsu
    exact hU s _ hs (inj hsu ▸ hu)
  · obtain ⟨k, hk⟩ := h.exists_smul_eq hD
      (p.map_mem _ _ (V.obj.tmul_mem_baseChangeWeightSpace _ 1 hx))
    obtain ⟨⟨n, m⟩, hnm⟩ := IsLocalization.surj (nonZeroDivisors ℤ[T;T⁻¹]) k
    refine ⟨c * m, r * n, mul_ne_zero hc (nonZeroDivisors.ne_zero m.2), inj ?_⟩
    change (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] ((c * m.1) • g.toLinearMap x) =
      1 ⊗ₜ ((r * n) • w₀)
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← algebraMap_smul
      (FractionRing ℤ[T;T⁻¹]) (c * m.1), ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) (r * n), hge,
      ← hk, map_smul, map_mul, map_mul, ← hw₀, smul_smul, smul_smul, smul_smul, ← hnm]
    change _ • h.vec = _
    congr 1
    ring

end Canon.RepQFd

end

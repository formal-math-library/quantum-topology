import Canon.RepresentationTheory.Modular.Demazure.CongruenceAlgebra
import Canon.RepresentationTheory.Modular.Graded
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

open TensorProduct

namespace CongruenceAlgebraSanity

/-- Membership in `Pi.congruenceSubalgebra` unfolded. -/
theorem mem_congr {A X : Type*} [CommRing A] {C : Set (X × X × A)} {ξ : X → A} :
    ξ ∈ Pi.congruenceSubalgebra A C ↔ ∀ c ∈ C, ξ c.1 - ξ c.2.1 ∈ Ideal.span {c.2.2} := Iff.rfl

/-- `(1, 4)` satisfies `ξ(0) ≡ ξ(1) (mod 3)`.
Catalogue: rt-def-module-e-s-congruence-compatible-w-functions. -/
theorem congruenceSubalgebra_test_mem :
    ![(1 : ℤ), 4] ∈ Pi.congruenceSubalgebra ℤ {((0 : Fin 2), (1 : Fin 2), (3 : ℤ))} := by
  rintro c rfl
  exact Ideal.mem_span_singleton.2 ⟨-1, by decide⟩

/-- Non-instance: `(1, 2)` does not satisfy `ξ(0) ≡ ξ(1) (mod 3)`.
Catalogue: rt-def-module-e-s-congruence-compatible-w-functions. -/
theorem congruenceSubalgebra_test_notMem :
    ![(1 : ℤ), 2] ∉ Pi.congruenceSubalgebra ℤ {((0 : Fin 2), (1 : Fin 2), (3 : ℤ))} := by
  intro h
  have h1 := Ideal.mem_span_singleton.1 (mem_congr.1 h _ rfl)
  revert h1
  decide

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
theorem isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] theorem unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum `A₁` of `PGL₂`: roots `±1`, coroots `±2`, indexed by `ℤˣ`. -/
def pgl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 1 one_ne_zero
  coroot := unitsScale 2 two_ne_zero
  root_coroot_two u := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp
  reflectionPerm_coroot u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

theorem pgl2_root (u : ℤˣ) : pgl2.root u = u := by simp [pgl2]

/-- `Pi.congruenceSubalgebra A C` is `Subalgebra.congruence` of
`Canon.RepresentationTheory.Modular.Graded` for the family `Subtype.val : C → X × X × A`.
Catalogue: rt-def-module-e-s-congruence-compatible-w-functions. -/
theorem congruenceSubalgebra_eq_congruence (A : Type*) {X : Type*} [CommRing A]
    (C : Set (X × X × A)) :
    Pi.congruenceSubalgebra A C = Subalgebra.congruence A (Subtype.val : C → X × X × A) :=
  Subalgebra.ext fun _ => ⟨fun h c => h c c.2, fun h c hc => h ⟨c, hc⟩⟩

section Conj
open RootPairing
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- `⟨g x, α_{g i}^∨⟩ = ⟨x, α_i^∨⟩` for `g ∈ Aut P`. -/
theorem toLinearMap_smul_coroot_indexEquiv (g : P.Aut) (x : M) (i : ι) :
    P.toLinearMap (g • x) (P.coroot (g.indexEquiv i)) = P.toLinearMap x (P.coroot i) := by
  have h := congrArg (fun f => f x)
    (Hom.weight_coweight_transpose_apply P P (P.coroot (g.indexEquiv i)) g.toHom)
  simp only [LinearMap.dualMap_apply, Hom.coroot_coweightMap_apply,
    _root_.Equiv.symm_apply_apply] at h
  convert h using 1 <;> simp [LinearMap.flip_apply]
  rfl

/-- `w s_α = s_{w α} w` in `W`. -/
theorem mul_ofIdx (w : P.weylGroup) (i : ι) :
    w * weylGroup.ofIdx P i = weylGroup.ofIdx P (w • i) * w := by
  refine Subtype.ext (Equiv.weightHom_injective P (LinearEquiv.ext fun x => ?_))
  change (w : P.Aut) • (Equiv.reflection P i • x) =
    Equiv.reflection P (w • i) • ((w : P.Aut) • x)
  have h := toLinearMap_smul_coroot_indexEquiv P w x i
  simp only [Equiv.reflection_smul, reflection_apply, smul_sub,
    smul_comm (w : P.Aut) _ (P.root i)]
  rw [← Equiv.root_indexEquiv_eq_smul P i (w : P.Aut)]
  congr 2
  exact h.symm

end Conj

end CongruenceAlgebraSanity

open CongruenceAlgebraSanity

namespace RootPairing
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (A : Type*) [CommRing A]
  [Algebra (SymmetricAlgebra ℤ (P.rootSpan ℤ)) A]

/-- 19.5(4): `(vξ)(x) = ξ(x v)` preserves `E_A`.
Catalogue: rt-def-congruence-condition-function-algebras-e-s-e-basis-w. -/
theorem rightTranslate_mem_congruenceAlgebra {ξ : P.weylGroup → A}
    (hξ : ξ ∈ P.congruenceAlgebra A) (v : P.weylGroup) :
    Pi.rightTranslate v ξ ∈ P.congruenceAlgebra A := by
  rintro c ⟨i, w, -, rfl⟩
  have h := mem_congr.1 hξ _ ⟨i, w * v, trivial, rfl⟩
  rw [← mul_assoc] at h
  simpa only [Pi.rightTranslate, DomMulAct.smul_apply, Equiv.symm_apply_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using h

/-- Non-instance: the indicator of `1` is not in `E_S` as soon as some `s_α ≠ 1`.
Catalogue: rt-def-congruence-condition-function-algebras-e-s-e-basis-w. -/
theorem single_one_notMem_congruenceAlgebra [DecidableEq P.weylGroup] {i : ι}
    (hi : weylGroup.ofIdx P i ≠ 1) :
    Pi.single 1 1 ∉ P.congruenceAlgebra (SymmetricAlgebra ℤ (P.rootSpan ℤ)) := by
  intro h
  have h1 := mem_congr.1 h _ ⟨i, 1, trivial, rfl⟩
  simp only [mul_one, Pi.single_apply, hi, if_false, if_true, zero_sub, Algebra.algebraMap_self,
    RingHom.id_apply, Ideal.neg_mem_iff, Ideal.mem_span_singleton] at h1
  obtain ⟨u, hu⟩ := h1
  have h2 := congrArg (SymmetricAlgebra.algebraMapInv (R := ℤ) (M := P.rootSpan ℤ)) hu
  simp [hRoot, SymmetricAlgebra.algebraMapInv_ι] at h2

/-- Degenerate: the empty root system imposes no congruence, `E_A = A^W`.
Catalogue: rt-def-e-s-algebra. -/
theorem congruenceAlgebra_of_isEmpty [IsEmpty ι] : P.congruenceAlgebra A = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_congr.2 fun _ ⟨i, _⟩ => isEmptyElim i

/-- Degenerate: over `A = S/m` (all `h_α ↦ 0`) the congruences become equalities.
Catalogue: rt-def-module-e-s-congruence-compatible-w-functions. -/
theorem mem_congruenceAlgebra_of_hRoot_eq_zero (h0 : ∀ i, algebraMap _ A (P.hRoot i) = 0)
    (ξ : P.weylGroup → A) :
    ξ ∈ P.congruenceAlgebra A ↔ ∀ i w, ξ (weylGroup.ofIdx P i * w) = ξ w := by
  refine ⟨fun h i w => ?_, fun h => mem_congr.2 ?_⟩
  · have h1 := mem_congr.1 h _ ⟨i, w, trivial, rfl⟩
    rwa [h0, Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero] at h1
  · rintro c ⟨i, w, -, rfl⟩
    rw [h0, Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero]
    exact h i w

/-- The map `E_S → E_A` induced by `S → A` (19.6).
Catalogue: rt-def-e-s-algebra. -/
theorem compLeft_mem_congruenceAlgebra {ξ : P.weylGroup → SymmetricAlgebra ℤ (P.rootSpan ℤ)}
    (hξ : ξ ∈ P.congruenceAlgebra (SymmetricAlgebra ℤ (P.rootSpan ℤ))) :
    (fun w => algebraMap _ A (ξ w)) ∈ P.congruenceAlgebra A := by
  rintro c ⟨i, w, -, rfl⟩
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 (mem_congr.1 hξ _ ⟨i, w, trivial, rfl⟩)
  refine Ideal.mem_span_singleton.2 ⟨algebraMap _ A u, ?_⟩
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hu
  simp only [← map_sub, hu, map_mul]

/-- Degenerate: `E_A(∅) = E_A`.
Catalogue: rt-con-e-b-e-b-general-s-algebra-b-s-k-s-z-k. -/
theorem congruenceAlgebraParabolic_empty :
    P.congruenceAlgebraParabolic A ∅ = P.congruenceAlgebra A := by
  ext ξ
  refine ⟨fun h => mem_congr.2 fun c hc => mem_congr.1 h c (Or.inl hc), fun h => ?_⟩
  rintro c (hc | ⟨w, v, hv, rfl⟩)
  · exact mem_congr.1 h c hc
  · rw [Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hv
    simp [hv]

/-- Elements of `E_A(I)` are constant on left cosets `w W_I`.
Catalogue: rt-con-e-b-e-b-general-s-algebra-b-s-k-s-z-k. -/
theorem apply_mul_ofIdx_of_mem_parabolic {I : Set ι} {ξ : P.weylGroup → A}
    (hξ : ξ ∈ P.congruenceAlgebraParabolic A I) {i : ι} (hi : i ∈ I) (w : P.weylGroup) :
    ξ (w * weylGroup.ofIdx P i) = ξ w := by
  have h := mem_congr.1 hξ _ (Or.inr ⟨w, _, Subgroup.subset_closure ⟨i, hi, rfl⟩, rfl⟩)
  rwa [Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero] at h

variable (i₀ : ι)

omit [Algebra (SymmetricAlgebra ℤ (P.rootSpan ℤ)) A] in
/-- `ζ̃(x) = ζ(x)` on both copies of `W`. -/
theorem doubleExtend_apply (ζ : P.weylGroup → A) (x : P.weylGroup ⊕ P.weylGroup) :
    P.doubleExtend A ζ x = ζ (Sum.elim id id x) := by
  rw [doubleExtend, AlgHom.pi_apply, Pi.evalAlgHom_apply]

/-- `E_A ⊆ E'_A`: `E'` imposes fewer congruences.
Catalogue: rt-con-e-s-e-functions-w-s-exempted-congruence-0. -/
theorem congruenceAlgebra_le_exempt : P.congruenceAlgebra A ≤ P.exemptCongruenceAlgebra A i₀ :=
  fun _ h => mem_congr.2 fun _ ⟨i, w, _, hc⟩ => mem_congr.1 h _ ⟨i, w, trivial, hc⟩

/-- Non-instance: `E'_S` keeps the congruence at `β ≠ ±w(α₀)`, so the indicator of `1` is not in
`E'_S` once some `s_β ≠ 1` has `β ≠ ±α₀`.
Catalogue: rt-con-e-s-e-functions-w-s-exempted-congruence-0. -/
theorem single_one_notMem_exemptCongruenceAlgebra [DecidableEq P.weylGroup] {i : ι}
    (hi : weylGroup.ofIdx P i ≠ 1) (hn : ¬P.IsSignedTranslate i₀ i 1) :
    Pi.single 1 1 ∉ P.exemptCongruenceAlgebra (SymmetricAlgebra ℤ (P.rootSpan ℤ)) i₀ := by
  intro h
  have h1 := mem_congr.1 h _ ⟨i, 1, hn, rfl⟩
  simp only [mul_one, Pi.single_apply, hi, if_false, if_true, zero_sub, Algebra.algebraMap_self,
    RingHom.id_apply, Ideal.neg_mem_iff, Ideal.mem_span_singleton] at h1
  obtain ⟨u, hu⟩ := h1
  have h2 := congrArg (SymmetricAlgebra.algebraMapInv (R := ℤ) (M := P.rootSpan ℤ)) hu
  simp [hRoot, SymmetricAlgebra.algebraMapInv_ι] at h2

/-- 19.10–19.11: the restriction to `W` of `ζ ∈ E^Q_A` lies in `E'_A`.
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
theorem comp_inl_mem_exempt {ζ : P.weylGroup ⊕ P.weylGroup → A}
    (hζ : ζ ∈ P.affineCongruenceAlgebra A i₀) :
    ζ ∘ Sum.inl ∈ P.exemptCongruenceAlgebra A i₀ := by
  refine mem_congr.2 fun c hc => ?_
  obtain ⟨i, w, hn, rfl⟩ := hc
  have h := mem_congr.1 hζ _ ⟨i, w, Or.inl ⟨hn, Or.inl rfl⟩⟩
  exact h

/-- 19.11: `ζ ↦ ζ̃` maps `E'_A` into `E^Q_A`.
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
theorem doubleExtend_mem_affine {ζ : P.weylGroup → A}
    (hζ : ζ ∈ P.exemptCongruenceAlgebra A i₀) :
    P.doubleExtend A ζ ∈ P.affineCongruenceAlgebra A i₀ := by
  refine mem_congr.2 fun c hc => ?_
  obtain ⟨i, w, ⟨hn, rfl | rfl⟩ | ⟨-, rfl⟩⟩ := hc
  · simpa only [doubleExtend_apply, Sum.elim_inl, id_eq] using mem_congr.1 hζ _ ⟨i, w, hn, rfl⟩
  · simpa only [doubleExtend_apply, Sum.elim_inr, id_eq] using mem_congr.1 hζ _ ⟨i, w, hn, rfl⟩
  · simp only [doubleExtend_apply, Sum.elim_inl, Sum.elim_inr, id_eq, sub_self,
      Submodule.zero_mem]

/-- 19.11(1): `ζ ↦ ζ̃` maps `E'_A` into `E''_A`.
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
theorem doubleExtend_mem_doubled {ζ : P.weylGroup → A}
    (hζ : ζ ∈ P.exemptCongruenceAlgebra A i₀) :
    P.doubleExtend A ζ ∈ P.doubledCongruenceAlgebra A i₀ := by
  refine mem_congr.2 fun c hc => ?_
  obtain hc | ⟨w, rfl⟩ := hc
  · exact mem_congr.1 (P.doubleExtend_mem_affine A i₀ hζ) c hc
  · simp only [doubleExtend_apply, Sum.elim_inl, Sum.elim_inr, id_eq, sub_self,
      Submodule.zero_mem]

/-- 19.11(1): elements of `E''_A` take the same value at `w` and `w s₀`.
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
theorem apply_inl_eq_inr_of_mem_doubled {ζ : P.weylGroup ⊕ P.weylGroup → A}
    (hζ : ζ ∈ P.doubledCongruenceAlgebra A i₀) (w : P.weylGroup) : ζ (.inl w) = ζ (.inr w) := by
  have h := mem_congr.1 hζ _ (Or.inr ⟨w, rfl⟩)
  rwa [Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero] at h

/-- 19.11(3): `ζ - ζ₁ ∈ E^Q_A(0)`, with `ζ₁ = (ζ|_W)~`.
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
theorem sub_doubleExtend_mem_idealZero (ζ : P.affineCongruenceAlgebra A i₀) :
    ζ - ⟨P.doubleExtend A (ζ.1 ∘ Sum.inl),
      P.doubleExtend_mem_affine A i₀ (P.comp_inl_mem_exempt A i₀ ζ.2)⟩ ∈
      P.affineCongruenceIdealZero A i₀ := by
  refine RingHom.mem_ker.2 (funext fun w => ?_)
  simp [doubleExtend_apply]

/-- 19.11(4): `ζ⁰(w s₀) = w h_{α₀}`: at `w = s_{α₀}` it is `-h_{α₀}`.
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
theorem zetaZero_inr_ofIdx_self :
    P.zetaZero A i₀ (.inr (weylGroup.ofIdx P i₀)) = -algebraMap _ A (P.hRoot i₀) := by
  have h : (weylGroup.ofIdx P i₀) • i₀ = P.reflectionPerm i₀ i₀ := by
    change (Equiv.reflection P i₀).indexEquiv i₀ = _
    rw [Equiv.reflection_indexEquiv]
  simp only [zetaZero, Sum.elim_inr, h, hRoot, rootSpanMem_reflectionPerm_self, map_neg]

/-- 19.11(4): `ζ⁰(s₀) = h_{α₀}` and `ζ⁰` vanishes on `W`.
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
theorem zetaZero_inr_one_and_inl (w : P.weylGroup) :
    P.zetaZero A i₀ (.inr 1) = algebraMap _ A (P.hRoot i₀) ∧ P.zetaZero A i₀ (.inl w) = 0 := by
  simp [zetaZero]

/-- 19.13(1): `η ↦ η̃` maps `E_A` into `E^Q_A` (19.10(5) from `w s_{α₀} = s_{w α₀} w`).
Catalogue: rt-con-embedding-e-s-e-s-q-via. -/
theorem twistExtend_mem_affine {η : P.weylGroup → A} (hη : η ∈ P.congruenceAlgebra A) :
    P.twistExtend A i₀ η ∈ P.affineCongruenceAlgebra A i₀ := by
  have twistExtend_apply : ∀ x, P.twistExtend A i₀ η x =
      η (Sum.elim id (· * weylGroup.ofIdx P i₀) x) := fun x => by
    rw [twistExtend, AlgHom.pi_apply, Pi.evalAlgHom_apply]
  refine mem_congr.2 fun c hc => ?_
  obtain ⟨i, w, ⟨-, rfl | rfl⟩ | ⟨hs, rfl⟩⟩ := hc
  · simpa only [twistExtend_apply, Sum.elim_inl, id_eq] using
      mem_congr.1 hη _ ⟨i, w, trivial, rfl⟩
  · simpa only [twistExtend_apply, Sum.elim_inr, mul_assoc] using
      mem_congr.1 hη _ ⟨i, w * weylGroup.ofIdx P i₀, trivial, rfl⟩
  · simp only [twistExtend_apply, Sum.elim_inl, Sum.elim_inr, id_eq, mul_ofIdx]
    have h := mem_congr.1 hη _ ⟨w • i₀, w, trivial, rfl⟩
    rw [← Ideal.neg_mem_iff, neg_sub] at h
    have hr : P.root (w • i₀) = (w : P.Aut) • P.root i₀ :=
      Equiv.root_indexEquiv_eq_smul P i₀ (w : P.Aut)
    have he : Ideal.span {algebraMap _ A (P.hRoot (w • i₀))} =
        Ideal.span {algebraMap _ A (P.hRoot i)} := by
      rcases hs with hs | hs
      · rw [hRoot, hRoot]
        congr 4
        exact Subtype.ext (hs.trans hr.symm).symm
      · have hm : P.rootSpanMem ℤ i = -P.rootSpanMem ℤ (w • i₀) :=
          Subtype.ext (hs.trans (congrArg Neg.neg hr.symm))
        rw [hRoot, hRoot, hm, map_neg, map_neg, Ideal.span_singleton_neg]
    exact he ▸ h

/-- 19.13(1)-(2): `η̃ ∈ Ẽ_A` for `η ∈ E_A`, i.e. `η̃ ∈ E^Q_A` and `η̃(w s₀) = η̃(w s_{α₀})`.
Catalogue: rt-con-embedding-e-s-e-s-q-via. -/
theorem twistExtend_mem_twisted {η : P.weylGroup → A} (hη : η ∈ P.congruenceAlgebra A) :
    P.twistExtend A i₀ η ∈ P.twistedCongruenceAlgebra A i₀ := by
  refine mem_congr.2 fun c hc => ?_
  obtain hc | ⟨w, rfl⟩ := hc
  · exact mem_congr.1 (P.twistExtend_mem_affine A i₀ hη) c hc
  · change η (w * weylGroup.ofIdx P i₀) - η (w * weylGroup.ofIdx P i₀) ∈ _
    rw [sub_self]
    exact Ideal.zero_mem _

omit [Algebra (SymmetricAlgebra ℤ (P.rootSpan ℤ)) A] in
/-- 19.13: `η ↦ η̃` is injective.
Catalogue: rt-con-embedding-e-s-e-s-q-via. -/
theorem twistExtend_injective : Function.Injective (P.twistExtend A i₀) :=
  fun _ _ h => funext fun w => congrFun h (.inl w)

/-- 19.13(2): elements of `Ẽ_A` satisfy `ζ(w s₀) = ζ(w s_{α₀})`, and `Ẽ_A ⊆ E^Q_A`.
Catalogue: rt-con-embedding-e-s-e-s-q-via. -/
theorem apply_inr_of_mem_twisted {ζ : P.weylGroup ⊕ P.weylGroup → A}
    (hζ : ζ ∈ P.twistedCongruenceAlgebra A i₀) (w : P.weylGroup) :
    ζ (.inr w) = ζ (.inl (w * weylGroup.ofIdx P i₀)) ∧ ζ ∈ P.affineCongruenceAlgebra A i₀ := by
  refine ⟨?_, mem_congr.2 fun c hc => mem_congr.1 hζ c (Or.inl hc)⟩
  have h := mem_congr.1 hζ _ (Or.inr ⟨w, rfl⟩)
  rwa [Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero] at h

variable (k : Type*) [Field k]

/-- 19.8: `S → S_k` sends `h_α` to `h_α ⊗ 1`.
Catalogue: rt-con-e-b-e-b-general-s-algebra-b-s-k-s-z-k. -/
theorem symToSymK_hRoot (i : ι) : P.symToSymK k (P.hRoot i) = P.hRootK k i := by
  simp [symToSymK, hRoot, hRootK]

/-- 19.8: `E_{S_k}` is cut out by the congruences modulo `h_α ⊗ 1`.
Catalogue: rt-con-e-b-e-b-general-s-algebra-b-s-k-s-z-k. -/
theorem mem_congruenceAlgebraK (ξ : P.weylGroup → SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ)) :
    ξ ∈ P.congruenceAlgebraK k ↔
      ∀ i w, ξ (weylGroup.ofIdx P i * w) - ξ w ∈ Ideal.span {P.hRootK k i} := by
  refine ⟨fun h i w => ?_, fun h => mem_congr.2 ?_⟩
  · simpa [RingHom.algebraMap_toAlgebra, symToSymK_hRoot] using
      mem_congr.1 h _ ⟨i, w, trivial, rfl⟩
  · rintro c ⟨i, w, -, rfl⟩
    simpa [RingHom.algebraMap_toAlgebra, symToSymK_hRoot] using h i w

/-- D.10: `h_α ⊗ 1 ∈ m` becomes `0` in `E_k`.
Catalogue: rt-con-e-k-fibre-e-s-k-augmentation-ideal. -/
theorem congruenceFibre_hRootK (i : ι) :
    (Ideal.Quotient.mk _ (algebraMap _ (P.congruenceAlgebraK k) (P.hRootK k i)) :
      P.CongruenceFibre k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (RingHom.mem_ker.2
    (SymmetricAlgebra.algebraMapInv_ι _)))

/-- D.10: `S_k` acts on `E_k` through `S_k / m = k`.
Catalogue: rt-con-e-k-fibre-e-s-k-augmentation-ideal. -/
theorem congruenceFibre_algebraMap (a : SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ)) :
    (Ideal.Quotient.mk _ (algebraMap _ (P.congruenceAlgebraK k) a) : P.CongruenceFibre k) =
      Ideal.Quotient.mk _ (algebraMap _ (P.congruenceAlgebraK k)
        (algebraMap k (SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ))
          (SymmetricAlgebra.algebraMapInv a))) := by
  refine Ideal.Quotient.eq.2 ?_
  rw [← map_sub]
  refine Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_)
  rw [map_sub, SymmetricAlgebra.algebraMap_leftInverse, sub_self]

variable [MulSemiringAction P.weylGroup (SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ))]
  (hk : ∀ (w : P.weylGroup) (c : k),
    w • algebraMap k (SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ)) c = algebraMap k _ c)
  (hh : ∀ (w : P.weylGroup) (i : ι), w • P.hRootK k i = P.hRootK k (w • i))
  (hF : ∀ a, (fun w : P.weylGroup => w • a) ∈ P.congruenceAlgebraK k)

/-- D.10: `F̄(a)` is the class of `F(a) = (w ↦ w(a))`.
Catalogue: rt-con-e-k-fibre-e-s-k-augmentation-ideal. -/
theorem congruenceFibreMap_apply (a : SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ)) :
    P.congruenceFibreMap k hk hh hF a = Ideal.Quotient.mk _ ⟨fun w => w • a, hF a⟩ := rfl

/-- D.10: on `W`-invariants `F̄` is the structure map `S_k → E_k`.
Catalogue: rt-con-e-k-fibre-e-s-k-augmentation-ideal. -/
theorem congruenceFibreMap_of_invariant {a : SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ)}
    (ha : ∀ w : P.weylGroup, w • a = a) :
    P.congruenceFibreMap k hk hh hF a = Ideal.Quotient.mk _ (algebraMap _ _ a) := by
  rw [congruenceFibreMap_apply]
  congr 1
  exact Subtype.ext (funext ha)

/-- D.10: `F̄(h_α ⊗ 1)` is the class of `w ↦ h_{wα} ⊗ 1` (the structure map gives `0`,
`congruenceFibre_hRootK`).
Catalogue: rt-con-e-k-fibre-e-s-k-augmentation-ideal. -/
theorem congruenceFibreMap_hRootK (i : ι) :
    P.congruenceFibreMap k hk hh hF (P.hRootK k i) =
      Ideal.Quotient.mk _ ⟨fun w => P.hRootK k (w • i), funext (hh · i) ▸ hF (P.hRootK k i)⟩ := by
  change Ideal.Quotient.mk _
    (⟨fun w => w • P.hRootK k i, hF _⟩ : P.congruenceAlgebraK k) = _
  congr 1
  exact Subtype.ext (funext (hh · i))

end RootPairing

namespace RootPairing.CompatibleRootGenerators
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {B : Type*} [CommRing B]
  [MulSemiringAction P.weylGroup B] {H : ι → B} (c : P.CompatibleRootGenerators B H)

/-- 13.1(1)-(2): `s_α(h_α) = h_{-α} = -h_α`.
Catalogue: rt-con-compatible-choice-generators-h-ideals-ah. -/
theorem ofIdx_smul_gen (i : ι) : weylGroup.ofIdx P i • c.gen i = -c.gen i := by
  rw [c.smul_gen, ← c.gen_neg]
  rfl

/-- 13.1(2)-(3): `h_β ≡ h_{s_α β} (mod h_α)`.
Catalogue: rt-con-compatible-choice-generators-h-ideals-ah. -/
theorem gen_sub_gen_mem (i j : ι) :
    c.gen j - c.gen (weylGroup.ofIdx P i • j) ∈ Ideal.span {c.gen i} := by
  rw [← c.smul_gen]
  exact c.sub_smul_mem _ _

/-- 13.1: `h_{-α}` also generates `A H_α`.
Catalogue: rt-con-compatible-choice-generators-h-ideals-ah. -/
theorem span_gen_neg (i : ι) : Ideal.span {c.gen (P.reflectionPerm i i)} = Ideal.span {H i} := by
  rw [c.gen_neg, Ideal.span_singleton_neg, c.span_gen]

end RootPairing.CompatibleRootGenerators

namespace CongruenceAlgebraSanity
open RootPairing

/-- Test (A₁): every root is `±w(α₀)`, so `E'_A` imposes nothing.
Catalogue: rt-con-e-s-e-functions-w-s-exempted-congruence-0. -/
theorem exemptCongruenceAlgebra_pgl2 (A : Type*) [CommRing A]
    [Algebra (SymmetricAlgebra ℤ (pgl2.rootSpan ℤ)) A] (i₀ : ℤˣ) :
    pgl2.exemptCongruenceAlgebra A i₀ = ⊤ := by
  refine eq_top_iff.2 fun ξ _ => mem_congr.2 ?_
  rintro c ⟨i, w, hn, rfl⟩
  refine absurd ?_ hn
  change pgl2.root i = (w : pgl2.Aut) • pgl2.root i₀ ∨
    pgl2.root i = -((w : pgl2.Aut) • pgl2.root i₀)
  rw [← Equiv.root_indexEquiv_eq_smul, pgl2_root, pgl2_root]
  rcases Int.units_eq_one_or i with rfl | rfl <;>
    rcases Int.units_eq_one_or ((w : pgl2.Aut).indexEquiv i₀) with h | h <;> simp [h]

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Test (5.9, Case 1, `p = 5`): `π(H_α) + ⟨μ + ρ, α^∨⟩ = 0` gives `n = p = 5`, not `0`.
Catalogue: rt-def-integer-n-attached-when-r-field. -/
theorem singularIntegerOne_zero :
    singularIntegerOne (0 : ZMod 5) 0
      ⟨5, by norm_num, by simp only [Int.cast_zero]; decide⟩ = 5 := by
  unfold singularIntegerOne
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by simp only [Int.cast_zero]; decide⟩, fun n hn h => ?_⟩
  interval_cases n <;> revert h <;> simp only [Int.cast_zero] <;> decide

/-- Test (5.9, Case 1, `p = 5`): `2 + 1 ≡ 3` gives `n = 3`.
Catalogue: rt-def-integer-n-attached-when-r-field. -/
theorem singularIntegerOne_three :
    singularIntegerOne (2 : ZMod 5) 1
      ⟨3, by norm_num, by simp only [Int.cast_one]; decide⟩ = 3 := by
  unfold singularIntegerOne
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by simp only [Int.cast_one]; decide⟩, fun n hn h => ?_⟩
  interval_cases n <;> revert h <;> simp only [Int.cast_one] <;> decide

/-- Test (5.9, Case 2, `ζ = 3 ∈ 𝔽₇`, `ζ²` of order `3`): `π(K_α)² = 1` gives `n = 3`.
Catalogue: rt-def-integer-n-attached-when-r-field. -/
theorem singularIntegerTwo_one :
    singularIntegerTwo (1 : ZMod 7) 3 0
      ⟨3, by norm_num, by simp only [mul_zero, zpow_zero, one_pow, mul_one]; decide⟩ = 3 := by
  unfold singularIntegerTwo
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by simp only [mul_zero, zpow_zero, one_pow, mul_one]; decide⟩,
    fun n hn h => ?_⟩
  interval_cases n <;> revert h <;> simp only [mul_zero, zpow_zero, one_pow, mul_one] <;> decide

/-- Test (5.9, Case 2): `π(K_α) = ζ` gives `n = 1`.
Catalogue: rt-def-integer-n-attached-when-r-field. -/
theorem singularIntegerTwo_zeta :
    singularIntegerTwo (3 : ZMod 7) 3 0
      ⟨1, by norm_num, by simp only [mul_zero, zpow_zero, mul_one]⟩ = 1 := by
  unfold singularIntegerTwo
  rw [Nat.find_eq_iff]
  exact ⟨⟨by norm_num, by simp only [mul_zero, zpow_zero, mul_one]⟩,
    fun n hn h => absurd h.1 (by omega)⟩

end CongruenceAlgebraSanity

namespace CongruenceAlgebraSanity
open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- `P.Aut` maps roots to roots: `w α = α_{w i}`. -/
theorem smul_mem_rootSpan (w : P.Aut) {x : M} (hx : x ∈ P.rootSpan ℤ) :
    w • x ∈ P.rootSpan ℤ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [← Equiv.root_indexEquiv_eq_smul]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => simp
  | add x y _ _ hx hy => simpa only [smul_add] using add_mem hx hy
  | smul n x _ hx => simpa only [smul_comm w n x] using Submodule.smul_mem _ n hx

/-- The action of `w ∈ Aut P` on `ℤR`. -/
noncomputable def rootSpanAct (w : P.Aut) : P.rootSpan ℤ →ₗ[ℤ] P.rootSpan ℤ :=
  (DistribSMul.toAddMonoidHom M w).toIntLinearMap.restrict fun _ hx =>
    smul_mem_rootSpan P w hx

theorem rootSpanAct_apply (w : P.Aut) (x : P.rootSpan ℤ) :
    (rootSpanAct P w x : M) = w • (x : M) := rfl

/-- The action of `w ∈ Aut P` on `S = Sym_ℤ(ℤR)`. -/
noncomputable def symAct (w : P.Aut) :
    SymmetricAlgebra ℤ (P.rootSpan ℤ) →ₐ[ℤ] SymmetricAlgebra ℤ (P.rootSpan ℤ) :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι ℤ _ ∘ₗ rootSpanAct P w)

theorem symAct_ι (w : P.Aut) (x : P.rootSpan ℤ) :
    symAct P w (SymmetricAlgebra.ι ℤ _ x) = SymmetricAlgebra.ι ℤ _ (rootSpanAct P w x) := by
  simp [symAct, SymmetricAlgebra.lift_ι_apply]

theorem symAct_one : symAct P 1 = AlgHom.id ℤ _ :=
  SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by
    change symAct P 1 (SymmetricAlgebra.ι ℤ _ x) = SymmetricAlgebra.ι ℤ _ x
    rw [symAct_ι]
    exact congrArg _ (Subtype.ext (one_smul P.Aut (x : M))))

theorem symAct_mul (w v : P.Aut) : symAct P (w * v) = (symAct P w).comp (symAct P v) :=
  SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by
    change symAct P (w * v) (SymmetricAlgebra.ι ℤ _ x) =
      symAct P w (symAct P v (SymmetricAlgebra.ι ℤ _ x))
    rw [symAct_ι, symAct_ι, symAct_ι]
    exact congrArg _ (Subtype.ext (mul_smul w v (x : M))))

/-- `W` acts on `S = Sym_ℤ(ℤR)` by ring automorphisms. -/
noncomputable instance weylSymAction :
    MulSemiringAction P.weylGroup (SymmetricAlgebra ℤ (P.rootSpan ℤ)) where
  smul w a := symAct P w a
  one_smul a := by
    change symAct P 1 a = a
    rw [symAct_one, AlgHom.id_apply]
  mul_smul w v a := by
    change symAct P (w * v) a = symAct P w (symAct P v a)
    rw [symAct_mul, AlgHom.comp_apply]
  smul_zero w := map_zero (symAct P w)
  smul_add w := map_add (symAct P w)
  smul_one w := map_one (symAct P w)
  smul_mul w := map_mul (symAct P w)

theorem weyl_smul_def (w : P.weylGroup) (a : SymmetricAlgebra ℤ (P.rootSpan ℤ)) :
    w • a = symAct P w a := rfl

/-- `w h_α = h_{w α}`. -/
theorem weyl_smul_hRoot (w : P.weylGroup) (i : ι) : w • P.hRoot i = P.hRoot (w • i) := by
  rw [weyl_smul_def, hRoot, symAct_ι, hRoot]
  congr 1
  exact Subtype.ext ((Equiv.root_indexEquiv_eq_smul P i (w : P.Aut)).symm)

/-- 13.1(3) on `S`: `a ≡ s_α(a) (mod h_α)`, from `x - s_α x = ⟨x, α^∨⟩ α` on `ℤR`. -/
theorem sub_ofIdx_smul_mem [P.IsCrystallographic] (a : SymmetricAlgebra ℤ (P.rootSpan ℤ))
    (i : ι) : a - weylGroup.ofIdx P i • a ∈ Ideal.span {P.hRoot i} := by
  induction a using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [weyl_smul_def, AlgHom.commutes, sub_self]
    exact Ideal.zero_mem _
  | ι x =>
    obtain ⟨n, hn⟩ := P.coroot'_apply_apply_mem_of_mem_span ℤ x.2 i
    rw [weyl_smul_def, symAct_ι, ← map_sub, Ideal.mem_span_singleton]
    have hx : x - rootSpanAct P (weylGroup.ofIdx P i) x = n • P.rootSpanMem ℤ i := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_sub, rootSpanAct_apply, weylGroup.ofIdx, Equiv.reflection_smul,
        reflection_apply, sub_sub_cancel, Submodule.coe_smul]
      rw [← hn, algebraMap_int_eq, eq_intCast, Int.cast_smul_eq_zsmul]
    refine ⟨(n : SymmetricAlgebra ℤ (P.rootSpan ℤ)), ?_⟩
    rw [hx, map_zsmul, zsmul_eq_mul, mul_comm, hRoot]
  | mul a b ha hb =>
    have h : a * b - weylGroup.ofIdx P i • (a * b) =
        (a - weylGroup.ofIdx P i • a) * b +
          weylGroup.ofIdx P i • a * (b - weylGroup.ofIdx P i • b) := by
      rw [smul_mul']; ring
    rw [h]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  | add a b ha hb =>
    rw [smul_add, add_sub_add_comm]
    exact add_mem ha hb

/-- The compatible generators `h_α = α ∈ S = Sym_ℤ(ℤR)` of AJS §13.1 for a crystallographic root
pairing (`A = S`, `H_α = h_α`). -/
noncomputable def symCompatibleRootGenerators [P.IsCrystallographic] :
    P.CompatibleRootGenerators (SymmetricAlgebra ℤ (P.rootSpan ℤ)) P.hRoot where
  gen := P.hRoot
  span_gen _ := rfl
  gen_neg i := by simp only [hRoot, rootSpanMem_reflectionPerm_self, map_neg]
  smul_gen := weyl_smul_hRoot P
  sub_smul_mem := sub_ofIdx_smul_mem P

instance pgl2_isCrystallographic : pgl2.IsCrystallographic :=
  ⟨fun i j => ⟨pgl2.pairing i j, rfl⟩⟩

/-- MODEL (type A₁, the root datum of `PGL₂`, roots `±1 ∈ ℤ`): `S = Sym_ℤ(ℤR) ≅ ℤ[h]`,
`W = {1, s}` with `s h = -h`, generators `h_{±α} = ±h` of the ideals `S H_{±α}`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §13.1 and §14.3.
Catalogue: rt-con-compatible-choice-generators-h-ideals-ah. -/
noncomputable def pgl2RootGens :
    pgl2.CompatibleRootGenerators
      (SymmetricAlgebra ℤ (pgl2.rootSpan ℤ))
      pgl2.hRoot :=
  symCompatibleRootGenerators _

end CongruenceAlgebraSanity


import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.ColourWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Separation
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Natural endomorphisms that single out invariants

An endomorphism of integral representations, natural in them, that vanishes on highest weight
vectors of non-zero weight has invariant values. Invariants of a pair of colours are proportional
to that of the coevaluation, and absent if the colours have different weights.

## Main statements

* `Canon.RepQFd.isInvariant_apply_of_natural`
* `Canon.RepQFd.IsColour.comp_comp_eq_zero`, `Canon.RepQFd.IsColour.exists_smul_comp_comp_eq`
* `Canon.RepQFd.IsColour.leftEvaluation_ne_zero`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}

namespace WeightRepresentation

universe u

variable {S : Type u} [CommRing S] {q : Sˣ} (V : WeightRepresentation R q)

/-- A vector of weight zero killed by every `E i` and `F i`. -/
def IsInvariant (x : V.space) : Prop :=
  x ∈ V.weightSpace 0 ∧ ∀ i, V.E i x = 0 ∧ V.F i x = 0

/-- The invariant vectors. -/
def invariants : Submodule S V.space :=
  V.weightSpace 0 ⊓ ⨅ i, LinearMap.ker (V.E i) ⊓ LinearMap.ker (V.F i)

theorem mem_invariants {x : V.space} : x ∈ V.invariants ↔ V.IsInvariant x := by
  simp [invariants, IsInvariant]

/-- An invariant vector is a morphism out of the unit. -/
def invariantHom {x : V.space} (hx : V.IsInvariant x) : 𝟙_ (WeightRepresentation R q) ⟶ V where
  toLinearMap := LinearMap.toSpanSingleton S V.space x
  map_mem μ r hr := by
    rcases eq_or_ne μ 0 with rfl | h
    · exact Submodule.smul_mem _ r hx.1
    · change r ∈ (unit R q).weightSpace μ at hr
      rw [unit_weightSpace_eq_bot R q h, Submodule.mem_bot] at hr
      subst hr
      change (0 : S) • x ∈ V.weightSpace μ
      rw [zero_smul]
      exact zero_mem _
  comm_E i r := by
    change (0 : S) • x = V.E i (r • x)
    rw [zero_smul, map_smul, (hx.2 i).1, smul_zero]
  comm_F i r := by
    change (0 : S) • x = V.F i (r • x)
    rw [zero_smul, map_smul, (hx.2 i).2, smul_zero]

end WeightRepresentation

namespace RepQFd

open WeightRepresentation

variable {d : ℕ}

/-- A vector is killed by an operator if its image in the extension is. -/
theorem apply_eq_zero_of_baseChange {V W : RepQFd R d}
    (f : V.obj.space →ₗ[ℤ[T;T⁻¹]] W.obj.space) {x : V.obj.space}
    (h : f.baseChange (FractionRing ℤ[T;T⁻¹]) (1 ⊗ₜ x) = 0) : f x = 0 :=
  tmul_one_injective (K := FractionRing ℤ[T;T⁻¹]) (by
    change (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] f x = 1 ⊗ₜ 0
    rw [TensorProduct.tmul_zero, ← h, LinearMap.baseChange_tmul])

/-- A highest weight vector of weight zero generates a line. -/
theorem F_eq_zero_of_weight_eq_zero (hd : 0 < d) {V : RepQFd R d}
    (h : (extension V).HighestVector) (h0 : h.weight = 0) (i : I) :
    (extension V).F i h.vec = 0 := by
  by_contra hne
  let g : (extension V).HighestVector :=
    { weight := -R.root i
      vec := (extension V).F i h.vec
      ne_zero := hne
      mem := by simpa [h0] using (extension V).F_mem i _ _ h.mem
      E_eq_zero := fun k => by
        rcases eq_or_ne k i with rfl | hk
        · have e := (extension V).E_F_self k _ _ h.mem
          rw [h.E_eq_zero k, map_zero, sub_zero, h0, map_zero] at e
          rw [e]
          simp [qInt, qNat]
        · rw [← Module.End.mul_apply, (extension V).E_F_ne k i hk, Module.End.mul_apply,
            h.E_eq_zero k, map_zero] }
  have := isDominant_weight hd g i
  simp [g, R.coroot_root, D.a_self] at this

open Classical in
/-- A natural endomorphism that kills the highest weight vectors of non-zero weight takes
invariant values. -/
theorem isInvariant_apply_of_natural (hD : D.IsFiniteType) (hd : 0 < d) {V : RepQFd R d}
    (M : V ⟶ V) (z : ℤ[T;T⁻¹])
    (hM : ∀ v l, v ∈ V.obj.weightSpace l → (∀ i, V.obj.E i v = 0) → v ≠ 0 →
      M.hom.toLinearMap v = if l = 0 then z • v else 0) (x : V.obj.space) :
    V.obj.IsInvariant (M.hom.toLinearMap x) := by
  classical
  have hq := extension_parameter_pow_ne_one hd
  set MK := mapBaseChange (FractionRing ℤ[T;T⁻¹]) M.hom
  have hvec : ∀ h : (extension V).HighestVector, MK.toLinearMap h.vec ∈
    (extension V).invariants := by
    intro h
    obtain ⟨c, hc, v, hv⟩ := exists_smul_eq_tmul h.vec
    have hcK : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c ≠ 0 := by simpa using hc
    refine (Submodule.smul_mem_iff _ hcK).1 ?_
    rw [← map_smul, hv]
    change M.hom.toLinearMap.baseChange _ (1 ⊗ₜ v) ∈ _
    have hv0 : v ≠ 0 := fun e => h.ne_zero (by
      rw [e, TensorProduct.tmul_zero] at hv
      exact (smul_eq_zero.1 hv).resolve_left hcK)
    rw [LinearMap.baseChange_tmul, hM v h.weight
      (mem_weightSpace_of_tmul (hv ▸ Submodule.smul_mem _ _ h.mem))
      (fun i => apply_eq_zero_of_baseChange _ (by
        rw [← hv, map_smul, show (V.obj.E i).baseChange _ h.vec = 0 from h.E_eq_zero i,
          smul_zero])) hv0]
    split_ifs with h0
    · rw [TensorProduct.tmul_smul, ← hv, ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) z]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((mem_invariants _).2
        ⟨h0 ▸ h.mem, fun i => ⟨h.E_eq_zero i, F_eq_zero_of_weight_eq_zero hd h h0 i⟩⟩))
    · rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
  have hrep : ∀ (h : (extension V).HighestVector) y,
      MK.toLinearMap (h.generated.incl.toLinearMap y) ∈ (extension V).invariants := fun h y => by
    refine (Submodule.span_le.2 ?_ : h.wordSpan ≤
      (extension V).invariants.comap MK.toLinearMap) y.2
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact hvec h
    | cons i w ih =>
      change MK.toLinearMap ((extension V).F i (h.wordVector w)) ∈ (extension V).invariants
      rw [MK.comm_F]
      have := ((mem_invariants _).1 ih).2 i
      rw [this.2]
      exact Submodule.zero_mem _
  obtain ⟨n, h, p, hsum⟩ := exists_sum_eq_id hD hq (extension V)
  have hmem : MK.toLinearMap (1 ⊗ₜ x) ∈ (extension V).invariants := by
    have e := LinearMap.congr_fun (congrArg Hom.toLinearMap hsum)
      ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] x)
    simp only [id_toLinearMap, LinearMap.id_coe, id_eq] at e
    rw [← e, show (∑ k, p k ≫ (h k).generated.incl).toLinearMap =
      ∑ k, (p k ≫ (h k).generated.incl).toLinearMap from map_sum
        (⟨⟨Hom.toLinearMap, rfl⟩, fun _ _ => rfl⟩ : (extension V ⟶ extension V) →+ _) _ _,
      LinearMap.sum_apply, map_sum]
    exact Submodule.sum_mem _ fun k _ => hrep (h k) _
  have h' := (mem_invariants _).1 hmem
  change IsInvariant (extension V)
    (M.hom.toLinearMap.baseChange (FractionRing ℤ[T;T⁻¹]) (1 ⊗ₜ x)) at h'
  rw [LinearMap.baseChange_tmul] at h'
  exact ⟨mem_weightSpace_of_tmul h'.1, fun i =>
    ⟨apply_eq_zero_of_baseChange _ (h'.2 i).1, apply_eq_zero_of_baseChange _ (h'.2 i).2⟩⟩

variable {W W' : RepQFd R d} {e : W ⟶ W} {r : ℤ[T;T⁻¹]} {μ : X} {w₀ : W.obj.space}

namespace IsColour

variable (hc : IsColour W e r μ w₀)

include hc in
/-- A morphism out of a colour that kills its vector kills the colour. -/
theorem comp_eq_zero_of_apply {f : W ⟶ W'} (h : f.hom.toLinearMap w₀ = 0) : e ≫ f = 0 := by
  refine InducedCategory.hom_ext (hom_ext (LinearMap.ext fun x => ?_))
  exact hc.generated (LinearMap.ker f.hom.toLinearMap) h
    (fun i v hv => LinearMap.mem_ker.2 ((f.hom.comm_F i v).trans (by
      rw [LinearMap.mem_ker.1 hv, map_zero])))
    (fun c v hc0 hv => by
      rw [LinearMap.mem_ker, map_smul, smul_eq_zero] at hv
      exact hv.resolve_left hc0)
    (LinearMap.mem_range_self _ x)

include hc in
/-- The endomorphisms of a colour are scalars. -/
theorem exists_smul_comp_comp_eq (g : W ⟶ W) :
    ∃ s t : ℤ[T;T⁻¹], s ≠ 0 ∧ s • (e ≫ g ≫ e) = t • e := by
  obtain ⟨s, t, hs, hst⟩ := hc.line (g.hom.toLinearMap (e.hom.toLinearMap w₀))
    (g.hom.map_mem μ _ (e.hom.map_mem μ _ hc.mem))
  refine ⟨s * r, t, mul_ne_zero hs hc.scalar_ne_zero, ?_⟩
  have h0 : ((s * r) • (e ≫ g ≫ e) - t • e).hom.toLinearMap w₀ = 0 := by
    change ((s * r) • (e ≫ g ≫ e) + -(t • e)).hom.toLinearMap w₀ = 0
    change (s * r) • e.hom.toLinearMap (g.hom.toLinearMap (e.hom.toLinearMap w₀)) +
      -(t • e.hom.toLinearMap w₀) = 0
    rw [mul_comm, mul_smul, hst, hc.apply_vec, smul_smul, smul_smul, mul_comm, add_neg_cancel]
  have h := hc.comp_eq_zero_of_apply h0
  rw [Preadditive.comp_sub, Linear.comp_smul, Linear.comp_smul, ← Category.assoc e e,
    hc.comp_self, Linear.smul_comp, smul_smul, smul_smul, mul_comm t r, ← smul_smul r t,
    mul_comm (s * r) r, ← smul_smul r (s * r), ← smul_sub] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 (congrArg (fun f : W ⟶ W => f.hom.toLinearMap) h)).elim
    (fun h => absurd h hc.scalar_ne_zero)
    fun h => InducedCategory.hom_ext (hom_ext h))

include hc in
/-- There are no morphisms between colours of different weights. -/
theorem comp_comp_eq_zero (hD : D.IsFiniteType) (hd : 0 < d) {e' : W' ⟶ W'} {r' : ℤ[T;T⁻¹]}
    {μ' : X} {w₀' : W'.obj.space} (hc' : IsColour W' e' r' μ' w₀') (hne : μ ≠ μ') (g : W ⟶ W') :
    e ≫ g ≫ e' = 0 := by
  classical
  have hq := extension_parameter_pow_ne_one hd
  let f : W ⟶ W' := g ≫ e'
  by_cases hu : f.hom.toLinearMap w₀ = 0
  · exact hc.comp_eq_zero_of_apply hu
  exfalso
  -- the image is a highest weight vector in the summand of the second colour
  have inj := tmul_one_injective (K := FractionRing ℤ[T;T⁻¹]) (V := W'.obj)
  have hne0 : ∀ y : W'.obj.space, y ≠ 0 →
      (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] y ≠ 0 := fun y hy h =>
    hy (inj (h.trans (TensorProduct.tmul_zero _ _).symm))
  have hhigh : ∀ y, ∀ i, W'.obj.E i y = 0 →
      (extension W').E i ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] y) = 0 := fun y i h =>
    (LinearMap.baseChange_tmul _ _ _).trans (by rw [h, TensorProduct.tmul_zero])
  let H : (extension W').HighestVector :=
    ⟨μ', 1 ⊗ₜ w₀', hne0 _ hc'.ne_zero, W'.obj.tmul_mem_baseChangeWeightSpace _ 1 hc'.mem,
      fun i => hhigh _ i (hc'.E_eq_zero i)⟩
  have hsub : ∀ y, (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] e'.hom.toLinearMap y ∈
      H.generated.toSubmodule := fun y => by
    let U : Submodule ℤ[T;T⁻¹] W'.obj.space :=
      ((H.generated.toSubmodule).restrictScalars ℤ[T;T⁻¹]).comap
        (TensorProduct.mk ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) W'.obj.space 1)
    refine hc'.generated U (H.wordVector_mem_wordSpan []) (fun i v hv => ?_)
      (fun c v hc0 hv => ?_) (LinearMap.mem_range_self _ y)
    · have := H.generated.F_mem' i _ hv
      change (W'.obj.F i).baseChange _ (1 ⊗ₜ v) ∈ H.generated.toSubmodule at this
      rwa [LinearMap.baseChange_tmul] at this
    · change (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (c • v) ∈ H.generated.toSubmodule at hv
      rw [TensorProduct.tmul_smul, ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) c] at hv
      have hcK : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c ≠ 0 := by simpa using hc0
      exact (Submodule.smul_mem_iff H.generated.toSubmodule hcK).1 hv
  let u : H.rep.HighestVector :=
    { weight := μ
      vec := ⟨1 ⊗ₜ f.hom.toLinearMap w₀, hsub _⟩
      ne_zero := fun h => hne0 _ hu (congrArg Subtype.val h)
      mem := W'.obj.tmul_mem_baseChangeWeightSpace _ 1 (f.hom.map_mem μ _ hc.mem)
      E_eq_zero := fun i => Subtype.ext (hhigh _ i (by
        rw [← f.hom.comm_E, hc.E_eq_zero i, map_zero])) }
  obtain ⟨η, hη, hμ⟩ := H.exists_nonneg_of_mem u.mem u.ne_zero
  obtain ⟨q, hq'⟩ := u.generated.exists_leftInverse_incl hD hq
  obtain ⟨k, hk⟩ := H.exists_smul_id_eq hD (q ≫ u.generated.incl)
  have hk0 : k ≠ 0 := fun h => by
    have e₁ := LinearMap.congr_fun (congrArg Hom.toLinearMap hk)
      (u.generated.incl.toLinearMap u.self.vec)
    have e₂ := LinearMap.congr_fun (congrArg Hom.toLinearMap hq') u.self.vec
    simp only [h, zero_smul, zero_toLinearMap, LinearMap.zero_apply, comp_toLinearMap,
      LinearMap.comp_apply] at e₁ e₂
    rw [e₂] at e₁
    exact u.ne_zero e₁.symm
  have htop : H.self.vec ∈ u.generated.toSubmodule := by
    have e₁ := LinearMap.congr_fun (congrArg Hom.toLinearMap hk) H.self.vec
    refine (Submodule.smul_mem_iff _ hk0).1 ?_
    change k • H.self.vec = _ at e₁
    rw [e₁]
    exact (q.toLinearMap H.self.vec).2
  obtain ⟨η', hη', hμ'⟩ := u.exists_nonneg_of_mem (μ := μ') (x := ⟨H.self.vec, htop⟩) H.self.mem
    (fun h => H.self.ne_zero (congrArg Subtype.val h))
  change μ = μ' - R.rootHom η at hμ
  change μ' = μ - R.rootHom η' at hμ'
  have h0 : R.rootHom (η + η') = R.rootHom 0 := by
    rw [map_add, map_zero]
    linear_combination (norm := module) hμ + hμ'
  obtain rfl : η = 0 := ((add_eq_zero_iff_of_nonneg hη hη').1
    (HighestVector.rootHom_injective hD h0)).1
  exact hne (by rw [hμ, map_zero, sub_zero])

end IsColour

variable {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)]

/-- The loop value of a colour is not zero. -/
theorem IsColour.leftEvaluation_ne_zero (hc : IsColour W e r μ w₀) (hD : D.IsFiniteType)
    (hb : R.IsBraidingForm d b) (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) :
    η_ W Wᘁ ≫ e ▷ Wᘁ ≫ RibbonCategory.leftEvaluation W ≠ 0 := by
  classical
  obtain ⟨s, κ, P, hs, hκ, htop, hval⟩ := hc.exists_meridian_value hD hb hbr
  intro h
  -- the meridian around the trivial strand
  have hv : (1 : ℤ[T;T⁻¹]) ∈ (𝟙_ (RepQFd R d)).obj.weightSpace 0 :=
    mem_unit_weightSpace_zero R _ 1
  have h1 := hval (𝟙_ _) (1 : ℤ[T;T⁻¹]) 0 hv fun i => rfl
  have h2 : meridian W e (𝟙_ (RepQFd R d)) = 0 := by
    have hmon : (𝟙_ (RepQFd R d)) ◁ e ≫ (β_ (𝟙_ (RepQFd R d)) W).hom ≫ (β_ W (𝟙_ _)).hom =
        (λ_ W).hom ≫ e ≫ (λ_ W).inv := by
      rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
      monoidal
    rw [meridian, hmon, rightPartialTrace_eq, pivotalEvaluation_eq_leftEvaluation]
    calc _ = 𝟙 _ ⊗≫ (η_ W Wᘁ ≫ e ▷ Wᘁ ≫ RibbonCategory.leftEvaluation W) ⊗≫ 𝟙 _ := by monoidal
      _ = 0 := by
        rw [h]
        simp [monoidalComp]
  rw [h2] at h1
  change s • (0 : ℤ[T;T⁻¹]) = (κ * P 0) * 1 at h1
  rw [smul_zero, mul_one] at h1
  have hP : P 0 = 0 := (mul_eq_zero.1 h1.symm).resolve_left hκ
  have := (htop 0 (fun i => by simp)).2
  rw [hP] at this
  simp at this

end RepQFd

end Canon

end

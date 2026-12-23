import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Colours
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace

/-!
# Loops that project pairs of colours on their invariants

Around a pair of colours of level `N`, a combination of meridians of level linear in `N` is zero
if the colours differ and otherwise a non-zero multiple of evaluation followed by coevaluation.

## Main statements

* `Canon.exists_comp_tensorHom_rightAdjointMate`
* `Canon.RepQFd.ColourFamily.exists_loops`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

section Category

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An invariant of `A ⊗ Bᘁ` moved by a pair of morphisms is the coevaluation followed by a bent
composite. -/
theorem exists_comp_tensorHom_rightAdjointMate {A B : C} (φ : 𝟙_ C ⟶ A ⊗ Bᘁ) :
    ∃ g : B ⟶ A, ∀ {A' B' : C} (f : A ⟶ A') (h : B' ⟶ B),
      φ ≫ (f ⊗ₘ hᘁ) = η_ B' B'ᘁ ≫ (h ≫ g ≫ f) ▷ B'ᘁ := by
  obtain ⟨g', hg⟩ := (tensorRightHomEquiv (𝟙_ C) B Bᘁ A).surjective φ
  have hφ : φ = η_ B Bᘁ ≫ ((λ_ B).inv ≫ g') ▷ Bᘁ := by
    rw [← hg]
    change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ B Bᘁ ≫ (α_ (𝟙_ C) B Bᘁ).inv ≫ g' ▷ Bᘁ = _
    monoidal
  refine ⟨(λ_ B).inv ≫ g', fun {A' B'} f h => ?_⟩
  rw [hφ, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, ← whisker_exchange,
    ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight]

end Category

namespace RepQFd

open WeightRepresentation
open RootDatum (weightNorm)

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  [Module.Free ℤ X] [Module.Finite ℤ X] {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ}
  [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)]

/-- A combination of meridians around an object. -/
def meridianSum {ι : Type*} [Fintype ι] (a : ι → ℤ[T;T⁻¹]) {W : ι → RepQFd R d}
    (f : ∀ j, W j ⟶ W j) (V : RepQFd R d) : V ⟶ V :=
  ∑ j, a j • meridian (W j) (f j) V

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
theorem meridianSum_naturality {ι : Type*} [Fintype ι] (a : ι → ℤ[T;T⁻¹]) {W : ι → RepQFd R d}
    (f : ∀ j, W j ⟶ W j) {V V' : RepQFd R d} (g : V ⟶ V') :
    g ≫ meridianSum a f V' = meridianSum a f V ≫ g := by
  simp only [meridianSum, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
    Linear.smul_comp, meridian_naturality]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
theorem meridianSum_apply {ι : Type*} [Fintype ι] (a : ι → ℤ[T;T⁻¹]) {W : ι → RepQFd R d}
    (f : ∀ j, W j ⟶ W j) (V : RepQFd R d) (x : V.obj.space) :
    (meridianSum a f V).hom.toLinearMap x =
      ∑ j, a j • (meridian (W j) (f j) V).hom.toLinearMap x := by
  let ev : (V ⟶ V) →+ V.obj.space :=
    { toFun := fun g => g.hom.toLinearMap x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum ev _ _

/-- The central line of the shift of a weight. -/
abbrev shiftLine (d : ℕ) {c : X →ₗ[ℤ] X} (hc : ∀ i x, R.coroot i (c x) = 0) (μ : X) : RepQFd R d :=
  centralLine d (fun i => hc i μ)

variable (F : ColourFamily R d)

include F in
open Classical in
/-- A combination of meridians of level linear in `N` is a non-zero scalar on the invariants of
every representation of level `N` and has invariant values there. -/
theorem ColourFamily.exists_invariant_projection (hR : R.IsReductive)
    (hb : R.IsBraidingForm d b) (hbn : Function.Injective b)
    (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) :
    ∃ C : ℕ, ∀ N, ∃ (m : ℕ) (W : Fin m → RepQFd R d) (f : ∀ j, W j ⟶ W j)
      (a : Fin m → ℤ[T;T⁻¹]) (z : ℤ[T;T⁻¹]), z ≠ 0 ∧ (∀ j, level (W j) ≤ C * (N + 1)) ∧
        (∀ V : RepQFd R d, level V ≤ N → ∀ x,
          V.obj.IsInvariant ((meridianSum a f V).hom.toLinearMap x)) ∧
        meridianSum a f (𝟙_ (RepQFd R d)) = z • 𝟙 _ := by
  obtain ⟨c, hc, hsymm, hpos⟩ := hb.exists_central_shift hbn hR
  obtain ⟨Cc, hCc⟩ := exists_weightNorm_apply_le c
  refine ⟨1 + Cc, fun N => ?_⟩
  choose w₀ hw₀ using fun μ : F.colours N => F.exists_isColour μ.2
  obtain ⟨a, z, hz, hsep⟩ := exists_meridian_separation hR.finiteType hb hbr hc hsymm hpos
    (F.zero_mem N) (fun μ hμ => F.isDominant hμ) (fun μ => F.obj μ.1) (fun μ => F.proj μ.1)
    (fun μ => F.scalar μ.1) w₀ hw₀
  let σ := (Fintype.equivFin (F.colours N)).symm
  refine ⟨Fintype.card (F.colours N),
    fun j => F.obj (σ j).1 ⊗ shiftLine d hc (σ j).1,
    fun j => F.proj (σ j).1 ▷ shiftLine d hc (σ j).1,
    fun j => a (σ j), z, hz, fun j => ?_, ?_, ?_⟩
  · refine (level_tensor _ _).trans ?_
    have h₁ := F.level_obj (σ j).2
    have h₂ := ((level_centralLine (d := d) (fun i => hc i (σ j).1)).trans (hCc _)).trans
      (Nat.mul_le_mul_left Cc (F.weightNorm_le (σ j).2))
    calc _ ≤ N + Cc * N := Nat.add_le_add h₁ h₂
      _ = (1 + Cc) * N := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ N)
  all_goals
    have hval : ∀ (V : RepQFd R d) (v : V.obj.space) (l : X), v ∈ V.obj.weightSpace l →
        (∀ i, V.obj.E i v = 0) → l ∈ F.colours N →
          (meridianSum (fun j => a (σ j))
            (W := fun j => F.obj (σ j).1 ⊗ shiftLine d hc (σ j).1)
            (fun j => F.proj (σ j).1 ▷ shiftLine d hc (σ j).1) V).hom.toLinearMap v =
          if l = 0 then z • v else 0 := fun V v l hv hE hl => by
      rw [meridianSum_apply]
      refine (Equiv.sum_comp σ (fun μ : F.colours N => a μ •
        (meridian (F.obj μ.1 ⊗ shiftLine d hc μ.1)
          (F.proj μ.1 ▷ shiftLine d hc μ.1) V).hom.toLinearMap v)).trans ?_
      exact hsep V v l hv hE hl
  · intro V hV x
    refine isInvariant_apply_of_natural hR.finiteType hb.pos _ z (fun v l hv hE hv0 => ?_) x
    refine hval V v l hv hE (F.colours_mono hV ?_)
    exact F.weight_mem V
      ⟨l, 1 ⊗ₜ v, fun h => hv0 (tmul_one_injective (K := FractionRing ℤ[T;T⁻¹])
        (h.trans (TensorProduct.tmul_zero _ _).symm)),
        V.obj.tmul_mem_baseChangeWeightSpace _ 1 hv,
        fun i => (LinearMap.baseChange_tmul _ _ _).trans
          (by rw [hE i, TensorProduct.tmul_zero])⟩
  · refine InducedCategory.hom_ext (hom_ext (LinearMap.ext_ring ?_))
    exact (hval (𝟙_ _) (1 : ℤ[T;T⁻¹]) 0 (mem_unit_weightSpace_zero R _ (1 : ℤ[T;T⁻¹]))
      (fun _ => rfl)
      (F.zero_mem N)).trans (if_pos rfl)

variable {N : ℕ}

omit [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)] in
/-- The invariants of a pair of colours of different weights are zero. -/
theorem ColourFamily.comp_tensorHom_eq_zero (hD : D.IsFiniteType) (hd : 0 < d) {μ μ' : X}
    (hμ : μ ∈ F.colours N) (hμ' : μ' ∈ F.colours N) (hne : μ ≠ μ')
    (φ : 𝟙_ (RepQFd R d) ⟶ F.obj μ ⊗ (F.obj μ')ᘁ) :
    φ ≫ (F.proj μ ⊗ₘ (F.proj μ')ᘁ) = 0 := by
  obtain ⟨w₀, hc⟩ := F.exists_isColour hμ
  obtain ⟨w₀', hc'⟩ := F.exists_isColour hμ'
  obtain ⟨g, hg⟩ := exists_comp_tensorHom_rightAdjointMate φ
  rw [hg, hc'.comp_comp_eq_zero hD hd hc (Ne.symm hne)]
  exact InducedCategory.hom_ext (hom_ext (LinearMap.ext_ring (LinearMap.congr_fun
    (f := TensorProduct.map (0 : _ →ₗ[ℤ[T;T⁻¹]] (F.obj μ).obj.space) LinearMap.id) (g := 0)
    (TensorProduct.map_zero_left _) _)))

omit [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)] in
/-- The invariants of twice the same colour are proportional to its coevaluation. -/
theorem ColourFamily.exists_smul_comp_tensorHom {μ : X} (hμ : μ ∈ F.colours N)
    (φ : 𝟙_ (RepQFd R d) ⟶ F.obj μ ⊗ (F.obj μ)ᘁ) :
    ∃ s t : ℤ[T;T⁻¹], s ≠ 0 ∧ s • (φ ≫ (F.proj μ ⊗ₘ (F.proj μ)ᘁ)) =
      t • (η_ (F.obj μ) (F.obj μ)ᘁ ≫ F.proj μ ▷ (F.obj μ)ᘁ) := by
  obtain ⟨w₀, hc⟩ := F.exists_isColour hμ
  obtain ⟨g, hg⟩ := exists_comp_tensorHom_rightAdjointMate φ
  obtain ⟨s, t, hs, hst⟩ := hc.exists_smul_comp_comp_eq g
  refine ⟨s, t, hs, ?_⟩
  rw [hg, ← Linear.comp_smul, ← Linear.comp_smul]
  refine congrArg (η_ (F.obj μ) (F.obj μ)ᘁ ≫ ·) ?_
  refine InducedCategory.hom_ext (hom_ext (TensorProduct.ext' fun x y => ?_))
  change s • ((F.proj μ ≫ g ≫ F.proj μ).hom.toLinearMap x ⊗ₜ[ℤ[T;T⁻¹]] y) =
    t • ((F.proj μ).hom.toLinearMap x ⊗ₜ y)
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  exact congrArg (fun f : F.obj μ ⟶ F.obj μ => f.hom.toLinearMap x ⊗ₜ[ℤ[T;T⁻¹]] y) hst

/-- On twice the same colour a natural endomorphism with invariant values is the evaluation
followed by the coevaluation, up to its value on the unit and the loop value of the colour. -/
theorem ColourFamily.smul_comp_meridianSum (hR : R.IsReductive) (hb : R.IsBraidingForm d b)
    (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) {μ : X} (hμ : μ ∈ F.colours N) :
    ∃ Δ : ℤ[T;T⁻¹], Δ ≠ 0 ∧ ∀ {ι : Type} [Fintype ι] (a : ι → ℤ[T;T⁻¹]) {W : ι → RepQFd R d}
      (f : ∀ j, W j ⟶ W j) (z : ℤ[T;T⁻¹]),
      (∀ x, (F.obj μ ⊗ (F.obj μ)ᘁ).obj.IsInvariant
        ((meridianSum a f (F.obj μ ⊗ (F.obj μ)ᘁ)).hom.toLinearMap x)) →
      meridianSum a f (𝟙_ (RepQFd R d)) = z • 𝟙 _ →
      Δ • ((F.proj μ ⊗ₘ (F.proj μ)ᘁ) ≫ meridianSum a f (F.obj μ ⊗ (F.obj μ)ᘁ)) =
        z • ((F.proj μ ⊗ₘ (F.proj μ)ᘁ) ≫ RibbonCategory.leftEvaluation (F.obj μ) ≫
          η_ (F.obj μ) (F.obj μ)ᘁ ≫ (F.proj μ ⊗ₘ (F.proj μ)ᘁ)) := by
  obtain ⟨w₀, hc⟩ := F.exists_isColour hμ
  set V := F.obj μ ⊗ (F.obj μ)ᘁ
  set P : V ⟶ V := F.proj μ ⊗ₘ (F.proj μ)ᘁ with hP
  set L : V ⟶ 𝟙_ _ := RibbonCategory.leftEvaluation (F.obj μ)
  set ω : 𝟙_ _ ⟶ V := η_ (F.obj μ) (F.obj μ)ᘁ ≫ F.proj μ ▷ (F.obj μ)ᘁ with hω
  have hηP : η_ (F.obj μ) (F.obj μ)ᘁ ≫ P = F.scalar μ • ω := by
    rw [hP, tensorHom_def', ← Category.assoc, coevaluation_comp_rightAdjointMate,
      Category.assoc, ← comp_whiskerRight, F.proj_comp, hω, ← Linear.comp_smul]
    refine congrArg (η_ (F.obj μ) (F.obj μ)ᘁ ≫ ·) ?_
    exact InducedCategory.hom_ext (hom_ext (TensorProduct.ext' fun x y =>
      (TensorProduct.smul_tmul' _ _ _).symm))
  set δ : ℤ[T;T⁻¹] := (ω ≫ L).hom.toLinearMap (1 : ℤ[T;T⁻¹]) with hδ
  have hδ0 : δ ≠ 0 := fun h => by
    refine hc.leftEvaluation_ne_zero hR.finiteType hb hbr ?_
    rw [← Category.assoc]
    exact InducedCategory.hom_ext (hom_ext (LinearMap.ext_ring h))
  refine ⟨δ * F.scalar μ, mul_ne_zero hδ0 (F.scalar_ne_zero μ), fun a W f z hinv hone => ?_⟩
  set M := meridianSum a f V
  have hcomm : P ≫ M = M ≫ P := meridianSum_naturality a f P
  have hL : M ≫ L = z • L := by
    rw [← meridianSum_naturality a f L, hone, Linear.comp_smul, Category.comp_id]
  suffices h : δ • (P ≫ M) = z • (P ≫ L ≫ ω) by
    rw [hηP, Linear.comp_smul, Linear.comp_smul, mul_comm δ, mul_smul, h, smul_smul, smul_smul,
      mul_comm]
  refine InducedCategory.hom_ext (hom_ext (LinearMap.ext fun x => ?_))
  change δ • M.hom.toLinearMap (P.hom.toLinearMap x) =
    z • ω.hom.toLinearMap (L.hom.toLinearMap (P.hom.toLinearMap x))
  have hMP : M.hom.toLinearMap (P.hom.toLinearMap x) = P.hom.toLinearMap (M.hom.toLinearMap x) :=
    congrArg (fun g : V ⟶ V => g.hom.toLinearMap x) hcomm
  obtain ⟨s, t, hs, hst⟩ := F.exists_smul_comp_tensorHom hμ ⟨V.obj.invariantHom (hinv x)⟩
  have h1 : s • M.hom.toLinearMap (P.hom.toLinearMap x) = t • ω.hom.toLinearMap (1 : ℤ[T;T⁻¹]) := by
    rw [hMP]
    have h := congrArg (fun g : 𝟙_ (RepQFd R d) ⟶ V => g.hom.toLinearMap (1 : ℤ[T;T⁻¹])) hst
    change s • P.hom.toLinearMap ((1 : ℤ[T;T⁻¹]) • M.hom.toLinearMap x) = _ at h
    rwa [one_smul] at h
  have h2 : s * (z * L.hom.toLinearMap (P.hom.toLinearMap x)) = t * δ := by
    have h := congrArg L.hom.toLinearMap h1
    have hLM : L.hom.toLinearMap (M.hom.toLinearMap (P.hom.toLinearMap x)) =
        z • L.hom.toLinearMap (P.hom.toLinearMap x) :=
      congrArg (fun g : V ⟶ 𝟙_ _ => g.hom.toLinearMap (P.hom.toLinearMap x)) hL
    rw [map_smul, map_smul, hLM] at h
    exact h
  set p : ℤ[T;T⁻¹] := L.hom.toLinearMap (P.hom.toLinearMap x) with hp
  have hωp : ω.hom.toLinearMap p = p • ω.hom.toLinearMap (1 : ℤ[T;T⁻¹]) := by
    conv_lhs => rw [← mul_one p]
    exact map_smul ω.hom.toLinearMap p (1 : ℤ[T;T⁻¹])
  rw [hωp]
  refine smul_right_injective _ hs ?_
  change s • δ • M.hom.toLinearMap (P.hom.toLinearMap x) = s • z • p • ω.hom.toLinearMap _
  rw [smul_comm s δ, h1, smul_smul, smul_smul, smul_smul, mul_assoc, h2, mul_comm]

/-- A combination of loops of linearly bounded level projects pairs of colours on their
invariants. -/
theorem ColourFamily.exists_loops (hR : R.IsReductive) (hb : R.IsBraidingForm d b)
    (hbn : Function.Injective b) (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) :
    ∃ C : ℕ, ∀ N, ∃ (m : ℕ) (W : Fin m → RepQFd R d) (f : ∀ j, W j ⟶ W j)
      (w : Fin m → ℤ[T;T⁻¹]), (∀ j, level (W j) ≤ C * (N + 1)) ∧
      (∀ a ∈ F.colours N, ∀ a' ∈ F.colours N, a ≠ a' → (F.proj a ⊗ₘ (F.proj a')ᘁ) ≫
        meridianSum w f (F.obj a ⊗ (F.obj a')ᘁ) = 0) ∧
      ∀ a ∈ F.colours N, ∃ z : ℤ[T;T⁻¹], z ≠ 0 ∧ (F.proj a ⊗ₘ (F.proj a)ᘁ) ≫
        meridianSum w f (F.obj a ⊗ (F.obj a)ᘁ) =
        z • ((F.proj a ⊗ₘ (F.proj a)ᘁ) ≫ RibbonCategory.leftEvaluation (F.obj a) ≫
          η_ (F.obj a) (F.obj a)ᘁ ≫ (F.proj a ⊗ₘ (F.proj a)ᘁ)) := by
  classical
  obtain ⟨C, hC⟩ := F.exists_invariant_projection hR hb hbn hbr
  refine ⟨2 * C, fun N => ?_⟩
  obtain ⟨m, W, f, w, z, hz, hW, hinv, hone⟩ := hC (2 * N)
  choose Δ hΔ hΔeq using fun a : F.colours N => F.smul_comp_meridianSum hR hb hbr a.2
  have hlvl : ∀ a ∈ F.colours N, ∀ a' ∈ F.colours N, level (F.obj a ⊗ (F.obj a')ᘁ) ≤ 2 * N :=
    fun a ha a' ha' => (level_tensor _ _).trans (by
      have h₁ := F.level_obj ha
      have h₂ := (level_rightDual (F.obj a')).trans (F.level_obj ha')
      omega)
  have hscale : ∀ V, meridianSum (fun j => (∏ a, Δ a) * w j) f V =
      (∏ a, Δ a) • meridianSum w f V := fun V => by
    simp only [meridianSum, Finset.smul_sum, mul_smul]
  refine ⟨m, W, f, fun j => (∏ a, Δ a) * w j, fun j => (hW j).trans ?_, fun a ha a' ha' hne => ?_,
    fun a ha => ?_⟩
  · calc C * (2 * N + 1) ≤ C * (2 * (N + 1)) := Nat.mul_le_mul_left C (by omega)
      _ = 2 * C * (N + 1) := by ring
  · rw [hscale, Linear.comp_smul]
    suffices h : (F.proj a ⊗ₘ (F.proj a')ᘁ) ≫ meridianSum w f (F.obj a ⊗ (F.obj a')ᘁ) = 0 by
      rw [h, smul_zero]
    rw [meridianSum_naturality]
    refine InducedCategory.hom_ext (hom_ext (LinearMap.ext fun x => ?_))
    have h := congrArg (fun g : 𝟙_ (RepQFd R d) ⟶ F.obj a ⊗ (F.obj a')ᘁ =>
      g.hom.toLinearMap (1 : ℤ[T;T⁻¹]))
      (F.comp_tensorHom_eq_zero hR.finiteType hb.pos ha ha' hne
        ⟨WeightRepresentation.invariantHom _ (hinv _ (hlvl a ha a' ha') x)⟩)
    change (F.proj a ⊗ₘ (F.proj a')ᘁ).hom.toLinearMap ((1 : ℤ[T;T⁻¹]) • _) = 0 at h
    rw [one_smul] at h
    exact h
  · refine ⟨(∏ b ∈ Finset.univ.erase ⟨a, ha⟩, Δ b) * z,
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b _ => hΔ b) hz, ?_⟩
    rw [hscale, Linear.comp_smul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ ⟨a, ha⟩), mul_smul,
      hΔeq ⟨a, ha⟩ w f z (hinv _ (hlvl a ha a ha)) hone, ← mul_smul]

end RepQFd

end Canon

end

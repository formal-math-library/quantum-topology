import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.IntegralColour

/-!
# Shifting colours by central weights

A weight on which every coroot vanishes is the weight of a one-dimensional integral representation.
Tensoring by it shifts a colour by that weight.

## Main definitions

* `Canon.RepQFd.centralLine`: the one-dimensional representation.

## Main statements

* `Canon.RepQFd.IsColour.tensor_centralLine`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.RepQFd

open WeightRepresentation

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X} {d : ℕ}

/-- The base ring in a weight on which every coroot vanishes, the operators acting by zero. -/
@[reducible]
def centralRepresentation {S : Type} [CommRing S] (R : RootDatum D X) (q : Sˣ) (χ : X)
    (hχ : ∀ i, R.coroot i χ = 0) : WeightRepresentation R q where
  space := S
  weightSpace μ := ⨆ _ : μ = χ, ⊤
  weightSpace_indep μ := by
    rcases eq_or_ne μ χ with rfl | h
    · exact Disjoint.mono_right (iSup₂_le fun ν hν => iSup_le fun e => absurd e hν)
        disjoint_bot_right
    · exact Disjoint.mono_left (iSup_le fun e => absurd e h) disjoint_bot_left
  iSup_weightSpace := eq_top_iff.2 (le_iSup_of_le χ (le_iSup_of_le rfl le_rfl))
  E _ := 0
  F _ := 0
  E_mem _ _ _ _ := Submodule.zero_mem _
  F_mem _ _ _ _ := Submodule.zero_mem _
  E_F_self i μ x hx := by
    rcases eq_or_ne μ χ with rfl | h
    · simp [hχ i, qInt, qNat]
    · rw [iSup_neg h, Submodule.mem_bot] at hx
      simp [hx]
  E_F_ne _ _ _ := rfl
  serre_E i j h := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases Nat.eq_zero_or_pos s with rfl | hs <;> simp_all [Nat.pos_iff_ne_zero]
  serre_F i j h := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases Nat.eq_zero_or_pos s with rfl | hs <;> simp_all [Nat.pos_iff_ne_zero]

/-- The one-dimensional integral representation of a weight on which every coroot vanishes. -/
def centralLine (d : ℕ) {χ : X} (hχ : ∀ i, R.coroot i χ = 0) : RepQFd R d :=
  ⟨centralRepresentation R (rootVariable ^ d) χ hχ, fun _ =>
    ⟨hasDividedPowers_zero _, hasDividedPowers_zero _⟩⟩

theorem weightSpace_centralLine_eq_bot {χ : X} (hχ : ∀ i, R.coroot i χ = 0) {μ : X} (h : μ ≠ χ) :
    (centralLine d hχ).obj.weightSpace μ = ⊥ :=
  iSup_neg h

theorem one_mem_centralLine {χ : X} (hχ : ∀ i, R.coroot i χ = 0) :
    (1 : ℤ[T;T⁻¹]) ∈ (centralLine d hχ).obj.weightSpace χ :=
  Submodule.mem_iSup_of_mem rfl Submodule.mem_top

variable {V : RepQFd R d} {e : V ⟶ V} {r : ℤ[T;T⁻¹]} {μ : X} {w₀ : V.obj.space}

/-- A colour tensored with a central line is a colour, of the shifted weight. -/
theorem IsColour.tensor_centralLine (hc : IsColour V e r μ w₀) {χ : X}
    (hχ : ∀ i, R.coroot i χ = 0) :
    IsColour (V ⊗ centralLine d hχ) (e ▷ centralLine d hχ) r (μ + χ) (w₀ ⊗ₜ (1 : ℤ[T;T⁻¹])) := by
  let ι : V.obj.space →ₗ[ℤ[T;T⁻¹]] (V ⊗ centralLine d hχ).obj.space :=
    (TensorProduct.rid ℤ[T;T⁻¹] V.obj.space).symm.toLinearMap
  have he : ∀ x, (e ▷ centralLine d hχ).hom.toLinearMap (ι x) = ι (e.hom.toLinearMap x) :=
    fun x => rfl
  have hFι : ∀ i x, (V ⊗ centralLine d hχ).obj.F i (ι x) = ι (V.obj.F i x) := fun i x => by
    refine (V.obj.tensorF_tmul (centralLine d hχ).obj i x (1 : ℤ[T;T⁻¹])).trans ?_
    exact (congrArg _ (TensorProduct.tmul_zero _ (V.obj.Kinv i x))).trans (add_zero _)
  refine ⟨hc.scalar_ne_zero, ?_, fun h => hc.ne_zero ?_,
    V.obj.tmul_mem_tensorWeightSpace _ hc.mem (one_mem_centralLine hχ), fun i => ?_, ?_, ?_, ?_⟩
  · rw [← MonoidalCategory.comp_whiskerRight, hc.comp_self]
    exact InducedCategory.hom_ext (hom_ext (TensorProduct.ext' fun x y => by
      change (r • e.hom.toLinearMap x) ⊗ₜ[ℤ[T;T⁻¹]] y = r • (e.hom.toLinearMap x ⊗ₜ y)
      rw [TensorProduct.smul_tmul']))
  · exact (TensorProduct.rid ℤ[T;T⁻¹] V.obj.space).symm.injective
      (h.trans (map_zero (TensorProduct.rid ℤ[T;T⁻¹] V.obj.space).symm).symm)
  · refine (V.obj.tensorE_tmul (centralLine d hχ).obj i w₀ (1 : ℤ[T;T⁻¹])).trans ?_
    rw [hc.E_eq_zero i, TensorProduct.zero_tmul, zero_add]
    exact TensorProduct.tmul_zero _ _
  · exact (he w₀).trans ((congrArg ι hc.apply_vec).trans (map_smul ι r w₀))
  · intro U h0 hF hsat
    have hle := hc.generated (U.comap ι) h0 (fun i v hv => Submodule.mem_comap.2
      ((hFι i v) ▸ hF i _ hv))
      (fun c v hc0 hv => hsat c _ hc0 (by rw [← map_smul]; exact hv))
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (TensorProduct.rid ℤ[T;T⁻¹] V.obj.space).symm.surjective y
    exact (he x).symm ▸ hle (LinearMap.mem_range_self _ x)
  · intro y hy
    obtain ⟨x, rfl⟩ := (TensorProduct.rid ℤ[T;T⁻¹] V.obj.space).symm.surjective y
    obtain ⟨s, t, hs, hst⟩ := hc.line _ (V.obj.weightProj_mem μ x)
    refine ⟨s, t, hs, ?_⟩
    have hproj : (V ⊗ centralLine d hχ).obj.weightProj (μ + χ) (ι x) =
        ι (V.obj.weightProj μ x) := by
      refine LinearMap.congr_fun (f := (V ⊗ centralLine d hχ).obj.weightProj (μ + χ) ∘ₗ ι)
        (g := ι ∘ₗ V.obj.weightProj μ) (V.obj.ext_weight fun l z hz => ?_) x
      have hmem : ι z ∈ (V ⊗ centralLine d hχ).obj.weightSpace (l + χ) :=
        V.obj.tmul_mem_tensorWeightSpace _ hz (one_mem_centralLine hχ)
      rcases eq_or_ne l μ with rfl | hl
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, weightProj_self _ hmem,
          V.obj.weightProj_self hz]
      · rw [LinearMap.comp_apply, LinearMap.comp_apply,
          weightProj_ne _ (fun e => hl (add_right_cancel e)) hmem, V.obj.weightProj_ne hl hz,
          map_zero]
    have hfix : ι (V.obj.weightProj μ x) = ι x :=
      hproj.symm.trans (weightProj_self _ hy)
    change s • (e ▷ centralLine d hχ).hom.toLinearMap (ι x) = t • ι w₀
    rw [← hfix, he, ← map_smul, hst, map_smul]

end Canon.RepQFd

end

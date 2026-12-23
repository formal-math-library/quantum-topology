import Canon.RepresentationTheory.GeometricLanglands.Oper.MiuraModels

noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct

open CategoryTheory AlgebraicGeometry

namespace MiuraModelsSanity

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- `[e₁] ⊕ [e₀] = R²`. -/
theorem isCompl_span_single (R : Type) [CommRing R] :
    IsCompl (Submodule.span R {(Pi.single 1 1 : Fin 2 → R)})
      (Submodule.span R {(Pi.single 0 1 : Fin 2 → R)}) := by
  refine ⟨Submodule.disjoint_def.2 fun x h1 h2 => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
    have ha : a = 0 := by simpa using (congrFun hb 1).symm
    simp [ha]
  · exact Submodule.mem_sup.2 ⟨x 1 • Pi.single 1 1,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), x 0 • Pi.single 0 1,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      funext fun i => by fin_cases i <;> simp⟩

/-- `2` is nilpotent in `ZMod 4`. -/
theorem mk_two_nilradical_zmod_four : Ideal.Quotient.mk (nilradical (ZMod 4)) 2 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 ⟨2, by decide⟩)

/-- `Q₀ = t p₋₁`: the nilpotent oper `∂ₜ + p₋₁` (zero residue). -/
def basicNilpOper (k : Type) [CommRing k] : NilpOperForm k 0 where
  form := !![0, 0; PowerSeries.X, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  form_one_zero := by simp
  constantCoeff_form_zero_zero := by simp

/-- `N₀ = δ(Q₀) = (-½, 0; 1, ½)`, the RS oper `∂ₜ + t⁻¹(p₋₁ - ρ̌)`. -/
def basicRegSingOper : PoleOperForm ℚ 1 where
  form := !![-PowerSeries.C (1 / 2 : ℚ), 0; 1, PowerSeries.C (1 / 2 : ℚ)]
  trace_form := by simp [Matrix.trace_fin_two]
  form_one_zero := rfl

/-- The span of a unimodular eigenvector of `t∇_{∂ₜ}` is a compatible `B⁻`-reduction. -/
theorem isLogHorizontalLine_span {k : Type} [CommRing k] (Q : Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (v : Fin 2 → k⟦X⟧) (hv : IsCoprime (v 0) (v 1)) (c : k⟦X⟧)
    (h : (fun i => PowerSeries.X * PowerSeries.derivative k (v i)) + Q.mulVec v = c • v) :
    IsLogHorizontalLine Q (Submodule.span k⟦X⟧ {v}) := by
  refine ⟨⟨v, hv, rfl⟩, fun w hw => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine Submodule.mem_span_singleton.2
    ⟨PowerSeries.X * PowerSeries.derivative k a + a * c, funext fun i => ?_⟩
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, Derivation.leibniz]
    at hi ⊢
  linear_combination (-a) * hi

/-- `[e₁]` is compatible with `∂ₜ + p₋₁`. -/
theorem isLogHorizontalLine_basic_single (k : Type) [CommRing k] :
    IsLogHorizontalLine (basicNilpOper k).form (Submodule.span k⟦X⟧ {Pi.single 1 1}) :=
  isLogHorizontalLine_span _ _ (by simp [isCoprime_one_right]) 0 (funext fun i => by
    fin_cases i <;> simp [basicNilpOper])

/-- `[(1, c - t)]` is compatible with `∂ₜ + p₋₁` (`t∂ₜ + Q₀` kills `(1, c - t)`), for every `c`. -/
theorem isLogHorizontalLine_basic_miuraLine (k : Type) [CommRing k] (c : k) :
    IsLogHorizontalLine (basicNilpOper k).form
      (Submodule.span k⟦X⟧ {![1, PowerSeries.C c - PowerSeries.X]}) :=
  isLogHorizontalLine_span _ _ (by simp [isCoprime_one_left]) 0 (funext fun i => by
    fin_cases i <;> simp [basicNilpOper])

/-- The line `[e₀]` of `F_B` is not compatible with `∂ₜ + p₋₁`. -/
theorem not_isLogHorizontalLine_basic_e0 :
    ¬ IsLogHorizontalLine (basicNilpOper ℚ).form (Submodule.span ℚ⟦X⟧ {Pi.single 0 1}) := by
  rintro ⟨-, h⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h _ (Submodule.mem_span_singleton_self _))
  have hX : (PowerSeries.X : ℚ⟦X⟧) = 0 := by
    simpa [basicNilpOper, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun ha 1).symm
  exact PowerSeries.X_ne_zero hX

/-- `g₁ = (1, 1; 0, 1)` carries `(Q₀, [e₁])` to `(1 +ᵥ Q₀, [(1, 1)])`: the same point of `MOp^nilp`. -/
theorem nilpMiuraOpers_gauge_one :
    (Quotient.mk _ ⟨(basicNilpOper ℚ, Submodule.span ℚ⟦X⟧ {Pi.single 1 1}),
        isLogHorizontalLine_basic_single ℚ, Set.mem_univ _⟩ : NilpMiuraOpers ℚ) =
      Quotient.mk _ ⟨((1 : ℚ⟦X⟧) +ᵥ basicNilpOper ℚ, Submodule.span ℚ⟦X⟧ {![1, 1]}),
        isLogHorizontalLine_span _ _ (by simp [isCoprime_one_left]) 0 (funext fun i => by
          fin_cases i <;> simp [basicNilpOper]), Set.mem_univ _⟩ := by
  refine Quotient.sound ⟨1, rfl, ?_⟩
  dsimp only
  rw [Submodule.map_span, Set.image_singleton]
  congr 2
  funext i
  fin_cases i <;> simp

/-- Two `B⁻`-reductions of the same nilpotent oper `Q₀` (`[e₁]` and `[(1, -t)]`) are different points
of `MOp^nilp`. -/
theorem nilpMiuraOpers_single_ne_miuraLine :
    (Quotient.mk _ ⟨(basicNilpOper ℚ, Submodule.span ℚ⟦X⟧ {Pi.single 1 1}),
        isLogHorizontalLine_basic_single ℚ, Set.mem_univ _⟩ : NilpMiuraOpers ℚ) ≠
      Quotient.mk _ ⟨(basicNilpOper ℚ,
        Submodule.span ℚ⟦X⟧ {![1, PowerSeries.C 0 - PowerSeries.X]}),
        isLogHorizontalLine_basic_miuraLine ℚ 0, Set.mem_univ _⟩ := by
  intro h
  obtain ⟨a, -, hL⟩ := Quotient.exact h
  dsimp only at hL
  have hv := Submodule.mem_span_singleton_self (R := ℚ⟦X⟧)
    (![1, PowerSeries.C 0 - PowerSeries.X] : Fin 2 → ℚ⟦X⟧)
  rw [hL, Submodule.map_span, Set.image_singleton, Submodule.mem_span_singleton] at hv
  obtain ⟨b, hb⟩ := hv
  have h0 := congrFun hb 0
  have h1 := congrFun hb 1
  simp at h0 h1
  have := congrArg PowerSeries.constantCoeff h0
  simp [h1] at this

/-- `δ(Q₀) = N₀`: the nilpotent oper `∂ₜ + p₋₁` is the RS oper `∂ₜ + t⁻¹(p₋₁ - ρ̌)`. -/
theorem toRegSing_basic :
    (CoweightNilpOpers.toRegSing (Quotient.mk _ (basicNilpOper ℚ) : NilpOpers ℚ)).1 =
      PoleOrderOpers.mk basicRegSingOper := by
  show PoleOrderOpers.mk _ = PoleOrderOpers.mk _
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basicNilpOper, basicRegSingOper]

/-- `[e₁]` (the `½`-eigenline of `N₀`) is compatible with `N₀`. -/
theorem isLogHorizontalLine_regSing_single :
    IsLogHorizontalLine basicRegSingOper.form (Submodule.span ℚ⟦X⟧ {Pi.single 1 1}) :=
  isLogHorizontalLine_span _ _ (by simp [isCoprime_one_right]) (PowerSeries.C (1 / 2))
    (funext fun i => by
      fin_cases i <;> simp [basicRegSingOper])

/-- `[(1, -1)]` (the `-½`-eigenline of `N₀`) is compatible with `N₀`. -/
theorem isLogHorizontalLine_regSing_anti :
    IsLogHorizontalLine basicRegSingOper.form (Submodule.span ℚ⟦X⟧ {![1, -1]}) :=
  isLogHorizontalLine_span _ _ (by simp [isCoprime_one_left]) (-PowerSeries.C (1 / 2))
    (funext fun i => by
      fin_cases i
      · simp [basicRegSingOper]
      · have h2 : (PowerSeries.C (2⁻¹ : ℚ) : ℚ⟦X⟧) + PowerSeries.C 2⁻¹ = 1 := by
          rw [← map_add, ← map_one PowerSeries.C]; norm_num
        simp [basicRegSingOper]
        linear_combination -h2)

/-- The two `B⁻`-reductions `[e₁]`, `[(1, -1)]` of the RS bundle of `δ(Q₀)` are different points of
`MOp^RS ×_{Op^RS} Op^nilp` over `Q₀` (`|W| = 2`). -/
theorem regSingMiuraNilpOpers_ne :
    (⟨(Quotient.mk _ ⟨(basicRegSingOper, Submodule.span ℚ⟦X⟧ {Pi.single 1 1}),
        isLogHorizontalLine_regSing_single, Set.mem_univ _⟩, Quotient.mk _ (basicNilpOper ℚ)),
        toRegSing_basic.symm⟩ : regSingMiuraNilpOpers ℚ) ≠
      ⟨(Quotient.mk _ ⟨(basicRegSingOper, Submodule.span ℚ⟦X⟧ {![1, -1]}),
        isLogHorizontalLine_regSing_anti, Set.mem_univ _⟩, Quotient.mk _ (basicNilpOper ℚ)),
        toRegSing_basic.symm⟩ := by
  intro h
  obtain ⟨a, ha, hL⟩ := Quotient.exact (congrArg (fun p : regSingMiuraNilpOpers ℚ => p.1.1) h)
  dsimp only at ha hL
  have ha0 : a = 0 := by
    simpa [basicRegSingOper, Matrix.mul_fin_two] using congrArg (fun N => N.form 0 0) ha
  subst ha0
  have hv := Submodule.mem_span_singleton_self (R := ℚ⟦X⟧) (![1, -1] : Fin 2 → ℚ⟦X⟧)
  rw [hL, Submodule.map_span, Set.image_singleton, Submodule.mem_span_singleton] at hv
  obtain ⟨b, hb⟩ := hv
  simpa using congrFun hb 0

/-- `(N₀, [e₁])` over `Q₀` is a point of the space `genericRegSingMiuraNilpOpers` of generic
regular-singular Miura nilpotent opers: `[e₁] ⊕ [e₀] = ℚ⟦t⟧²`. -/
theorem genericRegSingMiuraNilpOpers_point :
    (⟨(Quotient.mk _ ⟨(basicRegSingOper, Submodule.span ℚ⟦X⟧ {Pi.single 1 1}),
        isLogHorizontalLine_regSing_single, isCompl_span_single ℚ⟦X⟧⟩,
        Quotient.mk _ (basicNilpOper ℚ)), toRegSing_basic.symm⟩ :
        genericRegSingMiuraNilpOpers ℚ).1.2 = Quotient.mk _ (basicNilpOper ℚ) := rfl

/-- `MT(0) = β(Q₀)`: `∂ₜ + p₋₁` is the Miura transform of the zero `H`-connection. -/
theorem miuraTransformationLaurent_zero :
    miuraTransformationLaurent (0 : ℚ⸨X⸩) =
      CoweightNilpOpers.toLaurent (Quotient.mk _ (basicNilpOper ℚ) : NilpOpers ℚ) := by
  show Quotient.mk _ _ = Quotient.mk _ _
  congr 1
  show SlTwoOperForm.mk _ _ _ = SlTwoOperForm.mk _ _ _
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basicNilpOper, HahnSeries.ofPowerSeries_X,
    HahnSeries.single_mul_single]

/-- `(0, Q₀)` is a point of `MOp_gen(D×) ×_{Op(D×)} Op^nilp`. -/
theorem laurentMiuraNilpOpers_point :
    ((0 : ℚ⸨X⸩), (Quotient.mk _ (basicNilpOper ℚ) : NilpOpers ℚ)) ∈
      Set.range (Subtype.val : laurentMiuraNilpOpers ℚ → _) :=
  ⟨⟨_, miuraTransformationLaurent_zero⟩, rfl⟩

/-- Model 4 is Mathlib's fibre product of `MT : k⸨t⸩ → Op(D×)` and `β`. -/
theorem laurentMiuraNilpOpers_eq_pullback :
    laurentMiuraNilpOpers ℚ =
      Function.Pullback (miuraTransformationLaurent (k := ℚ)) (CoweightNilpOpers.toLaurent (m := 0)) :=
  rfl

/-- Model 2 is Mathlib's fibre product over `Op^RS`, `Op^nilp` mapping by `δ`. -/
theorem regSingMiuraNilpOpers_eq_pullback :
    ∃ f : Quotient (logMiuraSetoid (PoleOperForm.form (k := ℚ) (n := 1)) Set.univ) →
        PoleOrderOpers ℚ 1, regSingMiuraNilpOpers ℚ =
      Function.Pullback f fun χ : NilpOpers ℚ => (CoweightNilpOpers.toRegSing χ).1 :=
  ⟨_, rfl⟩

/-- Model 3 is Mathlib's fibre product over `Op^RS`, `Op^nilp` mapping by `δ`. -/
theorem genericRegSingMiuraNilpOpers_eq_pullback :
    ∃ f : Quotient (logMiuraSetoid (PoleOperForm.form (k := ℚ) (n := 1))
        {L | IsCompl L (Submodule.span ℚ⟦X⟧ {(Pi.single 0 1 : Fin 2 → ℚ⟦X⟧)})}) →
        PoleOrderOpers ℚ 1, genericRegSingMiuraNilpOpers ℚ =
      Function.Pullback f fun χ : NilpOpers ℚ => (CoweightNilpOpers.toRegSing χ).1 :=
  ⟨_, rfl⟩

/-- A line containing `e₁` is in the open cell `w = 1`. -/
theorem mem_bruhatCell_one {R : Type} [CommRing R] (L : Submodule R (Fin 2 → R))
    (h : (Pi.single 1 1 : Fin 2 → R) ∈ L) : L ∈ bruhatCell R 1 := by
  have htop : Submodule.pi {i : Fin 2 | (1 : Equiv.Perm (Fin 2))⁻¹ 1 < i}
      (fun _ => (⊥ : Submodule R R)) = ⊤ :=
    eq_top_iff.2 fun x _ => Submodule.mem_pi.2 fun i hi => by fin_cases i <;> simp at hi
  refine ⟨htop ▸ le_top, htop ▸ eq_top_iff.2 fun x _ => Submodule.mem_sup.2
    ⟨x 1 • Pi.single 1 1, L.smul_mem _ h, x 0 • Pi.single 0 1,
      Submodule.mem_pi.2 fun i hi => by fin_cases i <;> simp at hi ⊢,
      funext fun i => by fin_cases i <;> simp⟩⟩

/-- A line containing `e₀` and inside `{v₁ = 0}` is the point `[e₀]`, the cell `w = s`. -/
theorem mem_bruhatCell_swap {R : Type} [CommRing R] (L : Submodule R (Fin 2 → R))
    (h1 : L ≤ LinearMap.ker (LinearMap.proj (R := R) (φ := fun _ : Fin 2 => R) 1))
    (h0 : (Pi.single 0 1 : Fin 2 → R) ∈ L) : L ∈ bruhatCell R (Equiv.swap 0 1) := by
  have hle : L ≤ Submodule.pi {i : Fin 2 | (Equiv.swap 0 1)⁻¹ 1 < i} (fun _ => ⊥) :=
    fun v hv => Submodule.mem_pi.2 fun i hi => by
      fin_cases i
      · simp at hi
      · simpa using h1 hv
  refine ⟨hle, le_antisymm (sup_le hle fun v hv => Submodule.mem_pi.2 fun i hi => ?_) ?_⟩
  · have := Submodule.mem_pi.1 hv i (by fin_cases i <;> simp at hi ⊢)
    exact this
  · intro v hv
    have hv1 : v 1 = 0 := by simpa using Submodule.mem_pi.1 hv 1 (by simp)
    refine Submodule.mem_sup_left ?_
    have : v = v 0 • Pi.single 0 1 := funext fun i => by fin_cases i <;> simp [hv1]
    exact this ▸ L.smul_mem _ h0

/-- `[e₁]` is in the open cell `w = 1` and not in the point-cell `w = s` (`B·w⁻¹·B⁻`, not `B·w·B`). -/
theorem bruhatCell_single :
    Submodule.span ℚ {(Pi.single 1 1 : Fin 2 → ℚ)} ∈ bruhatCell ℚ 1 ∧
      Submodule.span ℚ {(Pi.single 1 1 : Fin 2 → ℚ)} ∉ bruhatCell ℚ (Equiv.swap 0 1) := by
  refine ⟨mem_bruhatCell_one _ (Submodule.mem_span_singleton_self _), fun ⟨h, _⟩ => ?_⟩
  have := Submodule.mem_pi.1 (h (Submodule.mem_span_singleton_self _)) 1 (by simp)
  simp at this

/-- `(Q₀, [e₁])` lies in the open stratum `MOp^{nilp,1}`. -/
theorem stratum_one_single :
    (Quotient.mk _ ⟨(basicNilpOper ℚ, Submodule.span ℚ⟦X⟧ {Pi.single 1 1}),
        isLogHorizontalLine_basic_single ℚ, Set.mem_univ _⟩ : NilpMiuraOpers ℚ) ∈
      NilpMiuraOpers.stratum 1 :=
  ⟨_, rfl, mem_bruhatCell_one _ (Submodule.subset_span
    ⟨Pi.single 1 1, Submodule.mem_span_singleton_self _, funext fun i => by fin_cases i <;> simp⟩)⟩

/-- `(Q₀, [(1, -t)])` lies in the closed stratum `MOp^{nilp,s}`: its fibre at `x` is `[e₀]`, though
the line is not `[e₀]` over `D`. -/
theorem stratum_swap_miuraLine :
    (Quotient.mk _ ⟨(basicNilpOper ℚ,
        Submodule.span ℚ⟦X⟧ {![1, PowerSeries.C 0 - PowerSeries.X]}),
        isLogHorizontalLine_basic_miuraLine ℚ 0, Set.mem_univ _⟩ : NilpMiuraOpers ℚ) ∈
      NilpMiuraOpers.stratum (Equiv.swap 0 1) := by
  refine ⟨_, rfl, mem_bruhatCell_swap _ (Submodule.span_le.2 ?_) (Submodule.subset_span
    ⟨![1, PowerSeries.C 0 - PowerSeries.X], Submodule.mem_span_singleton_self _,
      funext fun i => by fin_cases i <;> simp⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  simp

/-- Over `ZMod 4`, `(Q₀, [(1, 2 - t)])` lies in the thickened stratum `MOp^{nilp,s,th}`: its fibre
`[(1, 2)]` reduces to `[e₀]` over `ZMod 4 ⧸ nilradical` (it is not `[e₀]` over `ZMod 4`). -/
theorem thickenedStratum_swap_zmod_four :
    (Quotient.mk _ ⟨(basicNilpOper (ZMod 4),
        Submodule.span (ZMod 4)⟦X⟧ {![1, PowerSeries.C 2 - PowerSeries.X]}),
        isLogHorizontalLine_basic_miuraLine (ZMod 4) 2, Set.mem_univ _⟩ :
        NilpMiuraOpers (ZMod 4)) ∈ NilpMiuraOpers.thickenedStratum (Equiv.swap 0 1) := by
  refine ⟨_, rfl, mem_bruhatCell_swap _ (Submodule.span_le.2 ?_) (Submodule.subset_span
    ⟨![1, PowerSeries.C 2 - PowerSeries.X], Submodule.mem_span_singleton_self _,
      funext fun i => by fin_cases i <;> simp [mk_two_nilradical_zmod_four]⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  simp [mk_two_nilradical_zmod_four]

/-- `F(V₀) ≅ V₀ = z` for `U = z = V₀ = ℤ × ℤ`: a `U`-linear `φ : V₀ → V₀` is determined by, and
can take any value at, the vacuum vector `1` (`φ ↦ φ 1` is a bijection `Hom_U(V₀, V₀) → V₀`). -/
theorem vacuumHomFunctor_obj_self_bijective :
    Function.Bijective (fun φ : (ModuleCat.vacuumHomFunctor (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ)).obj
        (ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) => DFunLike.coe (F := (ℤ × ℤ) →ₗ[ℤ × ℤ] (ℤ × ℤ)) φ 1) :=
  ⟨fun _ _ h => LinearMap.ext_ring h, fun m => ⟨LinearMap.toSpanSingleton (ℤ × ℤ) (ℤ × ℤ) m,
    by simp⟩⟩

/-- `G(z) ≅ V₀` for `U = z = V₀ = ℤ × ℤ`: `V₀ ⊗_z z → V₀` is a bijection. -/
theorem vacuumTensorFunctor_obj_self_bijective :
    Function.Bijective (TensorProduct.rid (ℤ × ℤ) (ℤ × ℤ) :
      (ModuleCat.vacuumTensorFunctor (ℤ × ℤ) (ℤ × ℤ) (ℤ × ℤ)).obj (ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)) →
        ℤ × ℤ) :=
  (TensorProduct.rid (ℤ × ℤ) (ℤ × ℤ)).bijective

end MiuraModelsSanity


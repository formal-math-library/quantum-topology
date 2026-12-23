import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep

namespace QuantumSlTwo.BraidGroupRepSanity

noncomputable section

open QuantumSlTwo SlTwoBraidRep

/-- The leaf's homomorphism with the header's clause, at every number of strands: on the
summand of `c` the braid of a word `w` acts by `braidWordRep c w`. -/
def coloredBraidRep (m : ℕ) : ColoredBraidRep m where
  toHom := braidGroupRep m
  map_wordBraid :=
    (ColoredBraidLift.coloredBraidRep BraidRelation.generatorBraidRel m).map_wordBraid

/-- The member at three strands, where the braid relation of two adjacent generators bites. -/
def coloredBraidRepThree : ColoredBraidRep 3 := coloredBraidRep 3

/-- The member at one strand, where the braid group is trivial. -/
def coloredBraidRepOne : ColoredBraidRep 1 := coloredBraidRep 1

/-- On the summand of `c`, the braid of a word `w` acts by `braidWordRep c w`. -/
theorem braidGroupRep_wordBraid {m : ℕ} (c : Fin m → ℕ) (w : List (Fin (m - 1) × Bool))
    (x : TensorRep (RatFunc ℚ) c) :
    braidGroupRep m (wordBraid w) (DirectSum.of _ c x) =
      DirectSum.of _ (braidWordColoring c w) (braidWordRep c w x) :=
  (coloredBraidRep m).map_wordBraid c w x

/-- On one strand `τ` is the identity: the braid group on one strand is trivial. -/
theorem braidGroupRep_one (β : BraidGroup 1) : braidGroupRep 1 β = 1 := by
  obtain ⟨w, rfl⟩ := BraidWordColoring.wordBraid_surjective 1 β
  cases w with
  | nil => exact map_one _
  | cons l w =>
    have := l.1.isLt
    omega

theorem braidGroupRep_sigma {m : ℕ} (i : Fin (m - 1)) (c : Fin m → ℕ)
    (x : TensorRep (RatFunc ℚ) c) :
    braidGroupRep m (BraidGroup.sigma i) (DirectSum.of _ c x) =
      DirectSum.of _ (braidWordColoring c [(i, true)]) (braidWordRep c [(i, true)] x) := by
  have hw : wordBraid (m := m) [(i, true)] = BraidGroup.sigma i := by simp [wordBraid]
  rw [← hw]
  exact braidGroupRep_wordBraid c [(i, true)] x

/-- Separation: at two strands `τ(σ₁)` is not the identity, since it moves the summand of the
coloring `(1, 2)` to that of `(2, 1)`. -/
theorem braidGroupRep_two_sigma_ne_one :
    braidGroupRep 2 (BraidGroup.sigma (0 : Fin (2 - 1))) ≠ 1 := by
  intro h
  let c : Fin 2 → ℕ := ![1, 2]
  let x : TensorRep (RatFunc ℚ) c := tensorBasis _ c fun j => ⟨0, by fin_cases j <;> simp [c]⟩
  have hx : x ≠ 0 := (tensorBasis _ c).ne_zero _
  have key := braidGroupRep_sigma (m := 2) 0 c x
  rw [h] at key
  have hcol : braidWordColoring c [((0 : Fin (2 - 1)), true)] ≠ c := by
    intro hc
    have := congrFun hc 0
    simp [braidWordColoring, strandSwap, c] at this
  have hc := congrArg (fun z : ColoredTensor 2 => z c) key
  simp only [LinearEquiv.coe_one, id, DirectSum.of_eq_same] at hc
  rw [DirectSum.of_eq_of_ne _ _ _ hcol.symm] at hc
  exact hx hc

/-- Restricting to the summand of `c₁` and reading in the summand of an equal coloring `c₂`
gives back the operator. -/
theorem component_comp_lof_heq {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (hc : c₁ = c₂)
    (A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁) :
    (DirectSum.component (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c) c₂ ∘ₗ
      DirectSum.lof (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c) c₁ ∘ₗ A) ≍ A := by
  subst hc
  refine heq_of_eq (LinearMap.ext fun x => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.component.lof_self]

/-- At three strands, for `β = σ₁σ₂`, the target coloring of `τ(β)` at `(2, 3, 4)` is
`(4, 2, 3)`: the printed `(n₃, n₁, n₂)`. -/
theorem braidRep_three_target :
    (![2, 3, 4] : Fin 3 → ℕ) ∘
        ⇑(BraidGroup.toPerm 3 (BraidGroup.sigma (0 : Fin (3 - 1)) * BraidGroup.sigma 1))⁻¹ =
      ![4, 2, 3] := by
  have hw : wordBraid (m := 3) [((0 : Fin (3 - 1)), true), (1, true)] =
      BraidGroup.sigma 0 * BraidGroup.sigma 1 := by
    simp [wordBraid]
  rw [← hw, ← BraidWordColoring.coloring]
  funext j
  fin_cases j <;> simp [braidWordColoring, strandSwap, Equiv.swap_apply_def]

/-- At the unequal colours `2` and `3`, `B₋(3, 2) ∘ B₊(2, 3)` is the identity. -/
theorem braiding_false_comp_braiding_true_two_three :
    braiding false 3 2 ∘ₗ braiding true 2 3 = LinearMap.id :=
  braiding_false_comp_braiding_true 2 3

/-- The entry of `B₋` as the print shows it, with `f₊` in place of `f₋`. -/
def braidingCoeffMisprint (n₁ n₂ a b c d : ℕ) : RatFunc ℚ :=
  if a + b = c + d then fPlus n₁ n₂ a b ((b : ℤ) - c) else 0

/-- The operator `B₋(n₁, n₂)` as the print shows it, with `f₊` in place of `f₋`. -/
def braidingMisprint (n₁ n₂ : ℕ) :
    TensorProduct (RatFunc ℚ) (WeightRep (RatFunc ℚ) n₁) (WeightRep (RatFunc ℚ) n₂) →ₗ[RatFunc ℚ]
      TensorProduct (RatFunc ℚ) (WeightRep (RatFunc ℚ) n₂) (WeightRep (RatFunc ℚ) n₁) :=
  Matrix.toLin ((weightBasis _ n₁).tensorProduct (weightBasis _ n₂))
    ((weightBasis _ n₂).tensorProduct (weightBasis _ n₁))
    (Matrix.of fun cd ab => braidingCoeffMisprint n₁ n₂ ab.1 ab.2 cd.1 cd.2)

/-- With `f₊` in the line of `B₋`, `B₋(3, 2)` as we read it is not a left inverse of `B₊(2, 3)`:
the stated inverse, as we formalise it, fails in Lean, so the `f₊` there looks like a misprint and `f₋` is meant. -/
theorem braidingMisprint_comp_braiding_true_ne_id :
    braidingMisprint 3 2 ∘ₗ braiding true 2 3 ≠ LinearMap.id := by
  intro h
  have h2 : braidingMisprint 3 2 = braiding false 3 2 := by
    calc braidingMisprint 3 2
        = braidingMisprint 3 2 ∘ₗ (braiding true 2 3 ∘ₗ braiding false 3 2) := by
          rw [braiding_true_comp_braiding_false 3 2, LinearMap.comp_id]
      _ = (braidingMisprint 3 2 ∘ₗ braiding true 2 3) ∘ₗ braiding false 3 2 := by
          rw [LinearMap.comp_assoc]
      _ = braiding false 3 2 := by rw [h, LinearMap.id_comp]
  have h3 := congrFun (congrFun ((Matrix.toLin _ _).injective h2) (0, 0)) (0, 0)
  simp [braidingCoeffMisprint, braidingCoeff, fPlus, fMinus, qBinom, qFalling] at h3
  have hX : (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
  have h4 : (RatFunc.X : RatFunc ℚ) ^ (2 + 2) = 1 := by
    rw [pow_add]
    nth_rewrite 1 [← h3]
    exact inv_mul_cancel₀ hX
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h4
  have h5 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h4)
  simp at h5

/-- The only summand which `τ(β)` reaches from the summand of `c` is that of the permuted tuple,
and there it is `τ(β)(c)`. -/
theorem of_braidRep {m : ℕ} (β : BraidGroup m) (c : Fin m → ℕ) (x : TensorRep (RatFunc ℚ) c) :
    DirectSum.of (fun c => TensorRep (RatFunc ℚ) c) _ (braidRep β c x) =
      braidGroupRep m β (DirectSum.of _ c x) := by
  obtain ⟨w, rfl⟩ := BraidWordColoring.wordBraid_surjective m β
  have hb := braidGroupRep_wordBraid c w x
  have hc : braidWordColoring c w = c ∘ ⇑(BraidGroup.toPerm m (wordBraid w))⁻¹ :=
    BraidWordColoring.coloring m c w
  rw [hb]
  simp only [braidRep, LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_coe, hb]
  rw [← DirectSum.lof_eq_of (RatFunc ℚ), ← DirectSum.lof_eq_of (RatFunc ℚ)]
  generalize braidWordRep c w x = y
  generalize c ∘ ⇑(BraidGroup.toPerm m (wordBraid w))⁻¹ = d at hc
  revert y
  rw [hc]
  intro y
  rw [DirectSum.component.lof_self]

/-- For a word in the generators `τ` is the composite of the braiding operators of the letters,
the last letter first, so this composite depends only on the braid. -/
theorem braidRep_wordBraid {m : ℕ} (c : Fin m → ℕ) (w : List (Fin (m - 1) × Bool))
    (x : TensorRep (RatFunc ℚ) c) :
    DirectSum.of (fun c => TensorRep (RatFunc ℚ) c) _ (braidRep (wordBraid w) c x) =
      DirectSum.of _ (braidWordColoring c w) (braidWordRep c w x) := by
  rw [of_braidRep, braidGroupRep_wordBraid]

/-- Rule (1) at a positive generator: `τ(σ_i)` is `B₊(n_i, n_{i+1})` on the factors `i`, `i + 1`. -/
theorem braidRep_sigma {m : ℕ} (i : Fin (m - 1)) (c : Fin m → ℕ) (x : TensorRep (RatFunc ℚ) c) :
    DirectSum.of (fun c => TensorRep (RatFunc ℚ) c) _ (braidRep (BraidGroup.sigma i) c x) =
      DirectSum.of _ (c ∘ strandSwap i) (braidGenerator c i true x) := by
  rw [of_braidRep, braidGroupRep_sigma]
  rfl

/-- Rule (1) at a negative generator: `τ(σ_i⁻¹)` is `B₋(n_i, n_{i+1})` on those factors. -/
theorem braidRep_sigma_inv {m : ℕ} (i : Fin (m - 1)) (c : Fin m → ℕ)
    (x : TensorRep (RatFunc ℚ) c) :
    DirectSum.of (fun c => TensorRep (RatFunc ℚ) c) _ (braidRep (BraidGroup.sigma i)⁻¹ c x) =
      DirectSum.of _ (c ∘ strandSwap i) (braidGenerator c i false x) := by
  have hw : wordBraid (m := m) [(i, false)] = (BraidGroup.sigma i)⁻¹ := by simp [wordBraid]
  rw [of_braidRep, ← hw, braidGroupRep_wordBraid]
  rfl

/-- Rule (2): `τ(β'β'')` is `τ(β'')` followed by `τ(β')` at the permuted tuple. -/
theorem braidRep_mul {m : ℕ} (β β' : BraidGroup m) (c : Fin m → ℕ)
    (x : TensorRep (RatFunc ℚ) c) :
    DirectSum.of (fun c => TensorRep (RatFunc ℚ) c) _ (braidRep (β * β') c x) =
      DirectSum.of (fun c => TensorRep (RatFunc ℚ) c) _ (braidRep β _ (braidRep β' c x)) := by
  rw [of_braidRep, of_braidRep, of_braidRep, map_mul]
  rfl

/-- The trivial braid gives the identity. -/
theorem braidRep_one {m : ℕ} (c : Fin m → ℕ) (x : TensorRep (RatFunc ℚ) c) :
    DirectSum.of (fun c => TensorRep (RatFunc ℚ) c) _ (braidRep 1 c x) = DirectSum.of _ c x := by
  rw [of_braidRep, map_one]
  rfl

/-- Separation: `τ(σ_i)` is injective, hence not the zero map. -/
theorem braidRep_injective {m : ℕ} (β : BraidGroup m) (c : Fin m → ℕ) :
    Function.Injective (braidRep β c) := fun x y h => by
  have h' : braidGroupRep m β (DirectSum.of _ c x) = braidGroupRep m β (DirectSum.of _ c y) := by
    rw [← of_braidRep, ← of_braidRep, h]
  exact DirectSum.of_injective c ((braidGroupRep m β).injective h')

/-- A value: on `V(2) ⊗ V(2)` the entry of `τ(σ₁)` at the two lowest basis vectors is `X⁻¹`. -/
theorem braidRep_sigma_two_lowest :
    (tensorBasis (RatFunc ℚ) (fun _ : Fin 2 => 2)).repr
      ((DirectSum.of (fun c => TensorRep (RatFunc ℚ) c) _
        (braidRep (BraidGroup.sigma (0 : Fin (2 - 1))) (fun _ => 2)
          (tensorBasis _ (fun _ : Fin 2 => 2) fun _ => ⟨0, Nat.two_pos⟩))) (fun _ : Fin 2 => 2))
      (fun _ => ⟨0, Nat.two_pos⟩) = RatFunc.X⁻¹ := by
  rw [braidRep_sigma]
  let c : Fin 2 → ℕ := fun _ => 2
  let a : ∀ j, Fin (c j) := fun _ => ⟨0, Nat.two_pos⟩
  let b : ∀ j, Fin ((c ∘ strandSwap (0 : Fin (2 - 1))) j) := fun _ => ⟨0, Nat.two_pos⟩
  set_option maxRecDepth 4000 in
  change (tensorBasis (RatFunc ℚ) (c ∘ strandSwap (0 : Fin (2 - 1)))).repr
    ((DirectSum.of _ (c ∘ strandSwap (0 : Fin (2 - 1))) (braidGenerator c 0 true
      (tensorBasis _ c a))) (c ∘ strandSwap (0 : Fin (2 - 1)))) b = _
  rw [DirectSum.of_eq_same, ← LinearMap.toMatrix_apply, ← BraidWordCoordinates.matrixCoord_fin,
    BraidWordCoordinates.matrixCoord_braidGenerator]
  simp [c, a, b, braidingCoeff, fPlus, qBinom, qFalling]

/-- At three strands `τ(σ₁σ₂)` loses nothing from the colours `(1, 2, 3)`: it lands in the summand
of the permuted colours, which differs from the inversely permuted one. -/
theorem braidRep_three_ne_zero :
    braidRep (BraidGroup.sigma (0 : Fin (3 - 1)) * BraidGroup.sigma 1) ![1, 2, 3] ≠ 0 := by
  intro h
  let x : TensorRep (RatFunc ℚ) (![1, 2, 3] : Fin 3 → ℕ) :=
    tensorBasis _ _ fun j => ⟨0, by fin_cases j <;> simp⟩
  have hx : x ≠ 0 := (tensorBasis _ _).ne_zero _
  exact hx (braidRep_injective _ _ (a₁ := x) (a₂ := 0) (by rw [h]; rfl))

end

end QuantumSlTwo.BraidGroupRepSanity

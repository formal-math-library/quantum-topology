import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Product
import Canon.Models.KlrOneStrand

noncomputable section

namespace BoxProdRegularSanity

open CategoryTheory TensorProduct QuiverHecke SimpleGraph KlrOneStrand GradedKlrModule

/-- The generator `1_ν₁` of `R(ν₁)` is not zero: `ev 1_ν₁ = 1`. -/
theorem klrRegularGen_ne_zero : klrRegularGen G₁ ℚ ν₁ ≠ 0 := fun h => by
  have h1 : ev ((klrRegularGen G₁ ℚ ν₁ : G₁.klrRegular ℚ ν₁) : G₁.KlrHull ℚ ν₁.degree) = 1 :=
    ev_klrUnit
  rw [h, Submodule.coe_zero, map_zero] at h1
  exact zero_ne_one h1

/-- The element `x 1_ν₁` of `R(ν₁)`. -/
abbrev y₁ : G₁.klrRegular ℚ ν₁ := dot₁ • klrRegularGen G₁ ℚ ν₁

/-- `ev (x 1_ν₁) = 1`. -/
theorem ev_y₁ : ev ((y₁ : G₁.klrRegular ℚ ν₁) : G₁.KlrHull ℚ ν₁.degree) = 1 := by
  rw [Submodule.coe_smul, smul_eq_mul, map_mul, ev_dot]
  have h : ev ((klrRegularGen G₁ ℚ ν₁ : G₁.klrRegular ℚ ν₁) : G₁.KlrHull ℚ ν₁.degree) = 1 :=
    ev_klrUnit
  rw [h, one_mul]

/-- `x 1_ν₁ ≠ 0`. -/
theorem y₁_ne_zero : y₁ ≠ 0 := fun h => by
  have h1 := ev_y₁
  rw [h, Submodule.coe_zero, map_zero] at h1
  exact zero_ne_one h1

/-- `x 1_ν₁ ∈ R(ν₁)_2`: the dot has degree `2`. -/
theorem y₁_mem_two : y₁ ∈ (klrRegularModule G₁ ℚ ν₁).grading 2 := by
  refine mem_klrRegularPart.2 ?_
  rw [Submodule.coe_smul, smul_eq_mul]
  have h := SetLike.GradedMul.mul_mem dot₁_mem
    (klrUnit_mem_klrGradedPart (G := G₁) (k := ℚ) (ν := ν₁))
  rwa [add_zero] at h

/-- `x 1_ν₁ ∉ R(ν₁)_0`: a reading of `R(ν)` with the dots in degree `0` fails here (the parts
are independent, and `x 1_ν₁ ≠ 0`). -/
theorem y₁_not_mem_zero : y₁ ∉ (klrRegularModule G₁ ℚ ν₁).grading 0 := fun h => by
  have hd := (klrRegularPart_iSupIndep (G := G₁) (k := ℚ) (ν := ν₁)).pairwiseDisjoint
    (show (0 : ℤ) ≠ 2 by norm_num)
  exact y₁_ne_zero (Submodule.disjoint_def.1 hd y₁ h y₁_mem_two)

/-- In `R(ν₁){3}`, `1_ν₁` has degree `3`. -/
theorem gen_mem_three :
    (klrRegularGen G₁ ℚ ν₁ : ((klrRegularModule G₁ ℚ ν₁).shift 3).carrier) ∈
      ((klrRegularModule G₁ ℚ ν₁).shift 3).grading 3 :=
  klrRegularGen_mem 3

/-- In `R(ν₁){3}`, `1_ν₁` is not of degree `-3`: a reading of `{a}` that moves degrees down
fails here. -/
theorem gen_not_mem_neg_three :
    (klrRegularGen G₁ ℚ ν₁ : ((klrRegularModule G₁ ℚ ν₁).shift 3).carrier) ∉
      ((klrRegularModule G₁ ℚ ν₁).shift 3).grading (-3) := fun h => by
  have h' : klrRegularGen G₁ ℚ ν₁ ∈ G₁.klrRegularPart ℚ ν₁ (-3 - 3) := h
  rw [show (-3 : ℤ) - 3 = -6 by norm_num] at h'
  have h0 : klrRegularGen G₁ ℚ ν₁ ∈ G₁.klrRegularPart ℚ ν₁ 0 :=
    mem_klrRegularPart.2 klrUnit_mem_klrGradedPart
  have hd := (klrRegularPart_iSupIndep (G := G₁) (k := ℚ) (ν := ν₁)).pairwiseDisjoint
    (show (-6 : ℤ) ≠ 0 by norm_num)
  exact klrRegularGen_ne_zero (Submodule.disjoint_def.1 hd _ h' h0)

/-- `1_ν₁` in `R(ν₁){3}`. -/
abbrev g₃ : ((klrRegularModule G₁ ℚ ν₁).shift 3).carrier := klrRegularGen G₁ ℚ ν₁

/-- In `R(ν₁){3}`, `x 1_ν₁` has degree `3 + 2 = 5`; the inclusion into `R` takes it into `R_2`
(the shift is undone), and its value is not zero. -/
theorem regularIncl_y₁ :
    regularIncl G₁ ℚ ν₁ 3 (dot₁ • g₃) ∈ G₁.klrGradedPart ℚ ν₁.degree 2 ∧
      ev (regularIncl G₁ ℚ ν₁ 3 (dot₁ • g₃)) = 1 := by
  have h5 := ((klrRegularModule G₁ ℚ ν₁).shift 3).gen_smul_mem
    (Gen.dot ⟨0, by rw [ν₁_degree]; exact Nat.one_pos⟩ s₁) 3 _ (klrRegularGen_mem 3)
  rw [klrDegree_dot] at h5
  have h2 := regularIncl_mem h5
  rw [show (3 : ℤ) + 2 - 3 = 2 by norm_num] at h2
  refine ⟨h2, ?_⟩
  rw [LinearMap.map_smul, smul_eq_mul, map_mul, ev_dot]
  have h : ev (regularIncl G₁ ℚ ν₁ 3 g₃) = 1 := ev_klrUnit
  rw [h, one_mul]

/-- `R(ν₁){0}`. -/
abbrev R₀ : G₁.GradedKlrModule ℚ ν₁ := (klrRegularModule G₁ ℚ ν₁).shift 0

/-- `1_ν₁` in `R(ν₁){0}`. -/
abbrev g₀ : R₀.carrier := klrRegularGen G₁ ℚ ν₁

/-- `x 1_ν₁` in `R(ν₁){0}`. -/
abbrev y₀ : R₀.carrier := dot₁ • g₀

/-- `1_ν₁ ⊗ 1_ν₁` in `R(ν₁){0} ⊠ R(ν₁){0}`. -/
abbrev w₀ : (R₀.boxProd R₀).carrier := g₀ ⊗ₜ[ℚ] g₀

/-- The map `p ⊗ q ↦ (p ⊗ q)(1 ⊗ 1)` into `R(ν₁){0} ⊠ R(ν₁){0}` takes `x 1 ⊗ 1` to itself: the
action is on the left of both factors (a reading that forgets `p` gives another value;
`R(ν₁)` is commutative, so left and right are not separated). -/
theorem regularBoxLin_y₁ :
    regularBoxLin (R₀.boxProd R₀) 0 0 w₀ (y₀ ⊗ₜ[ℚ] g₀) =
      (y₀ ⊗ₜ[ℚ] g₀ : (R₀.boxProd R₀).carrier) := by
  rw [regularBoxLin_tmul]
  show boxAct R₀ R₀ _ (g₀ ⊗ₜ[ℚ] g₀) = _
  rw [boxAct_tmul_tmul]
  exact congrArg₂ (fun (x y : R₀.carrier) => x ⊗ₜ[ℚ] y) (smul_klrRegularGen 0 y₀)
    (smul_klrRegularGen 0 g₀)

/-- The main theorem at `ν₁`, `a = 3`: `R(ν₁){3}` is projective in `R(ν₁)-mod` (a non-zero
object: `klrRegularGen_ne_zero`, graded in degrees `3, 5, 7, …`). -/
theorem projective_three : Projective (klrRegularMod G₁ ℚ ν₁ 3) :=
  projective_klrRegularMod ν₁ 3

/-- The main theorem at `ν₁, ν₁`, `a = 1`, `b = 2`: `R(ν₁){1} ⊠ R(ν₁){2}` is projective in
`R(ν₁) ⊗ R(ν₁)-mod`. -/
theorem projective_boxProd_one_two :
    Projective (boxProdMod (klrRegularMod G₁ ℚ ν₁ 1) (klrRegularMod G₁ ℚ ν₁ 2)) :=
  projective_boxProd_klrRegularMod ν₁ ν₁ 1 2

/-- Through the projectivity of `R(ν₁){3}`: the identity of `R(ν₁){3}` factors through every
epimorphism onto it (here the identity itself). -/
theorem factors_three :
    ∃ f' : klrRegularMod G₁ ℚ ν₁ 3 ⟶ klrRegularMod G₁ ℚ ν₁ 3, f' ≫ 𝟙 _ = 𝟙 _ :=
  Projective.factors (self := projective_three) (𝟙 _) (𝟙 _)

/-- The shifts `(1, 4)`. -/
abbrev a₂ : Fin 2 → ℤ := ![1, 4]

/-- The second generator of `R(ν₁){1} ⊕ R(ν₁){4}`. -/
abbrev u₂ : (klrFreeModule G₁ ℚ ν₁ a₂).carrier :=
  DirectSum.of (fun l => ((klrRegularModule G₁ ℚ ν₁).shift (a₂ l)).carrier) 1
    (klrRegularGen G₁ ℚ ν₁)

/-- In `R(ν₁){1} ⊕ R(ν₁){4}`, the second generator has degree `4`. -/
theorem u₂_mem_four : u₂ ∈ (klrFreeModule G₁ ℚ ν₁ a₂).grading 4 :=
  GradedKlrModule.of_mem_directSumGrading (fun l => (klrRegularModule G₁ ℚ ν₁).shift (a₂ l))
    (klrRegularGen_mem (G := G₁) (k := ℚ) (ν := ν₁) (a₂ 1))

/-- In `R(ν₁){1} ⊕ R(ν₁){4}`, the second generator does not have degree `1` (each summand keeps
its own shift: a reading with one shift for all summands fails here). -/
theorem u₂_not_mem_one : u₂ ∉ (klrFreeModule G₁ ℚ ν₁ a₂).grading 1 := fun h => by
  have h1 : klrRegularGen G₁ ℚ ν₁ ∈ G₁.klrRegularPart ℚ ν₁ (1 - 4) := by
    have := h 1
    simp only [u₂] at this
    exact this
  rw [show (1 : ℤ) - 4 = -3 by norm_num] at h1
  have h0 : klrRegularGen G₁ ℚ ν₁ ∈ G₁.klrRegularPart ℚ ν₁ 0 :=
    mem_klrRegularPart.2 klrUnit_mem_klrGradedPart
  have hd := (klrRegularPart_iSupIndep (G := G₁) (k := ℚ) (ν := ν₁)).pairwiseDisjoint
    (show (-3 : ℤ) ≠ 0 by norm_num)
  exact klrRegularGen_ne_zero (Submodule.disjoint_def.1 hd _ h1 h0)

/-- The shift `(2)`. -/
abbrev a₁ : Fin 1 → ℤ := fun _ => 2

/-- `x 1_ν₁` in `R(ν₁){2}`. -/
abbrev y₂ : ((klrRegularModule G₁ ℚ ν₁).shift 2).carrier := dot₁ • klrRegularGen G₁ ℚ ν₁

/-- `ev (x 1) = 1` in `R(ν₁){2}`. -/
theorem ev_y₂ : ev (regularIncl G₁ ℚ ν₁ 2 y₂) = 1 := by
  have e1 : regularIncl G₁ ℚ ν₁ 2 y₂ = dot₁ • regularIncl G₁ ℚ ν₁ 2
      (klrRegularGen G₁ ℚ ν₁ : ((klrRegularModule G₁ ℚ ν₁).shift 2).carrier) :=
    (regularIncl G₁ ℚ ν₁ 2).map_smul dot₁ _
  have h' : ev (regularIncl G₁ ℚ ν₁ 2
      (klrRegularGen G₁ ℚ ν₁ : ((klrRegularModule G₁ ℚ ν₁).shift 2).carrier)) = 1 := ev_klrUnit
  rw [e1, smul_eq_mul, map_mul, ev_dot, h', one_mul]

/-- `freeLin` computes: `R(ν₁){2} → R(ν₁){0}`, `1 ↦ x 1`, sends `x 1` to `x² 1`, whose value
under `ev` is `1` (not zero). -/
theorem ev_freeLin :
    ev (regularIncl G₁ ℚ ν₁ 0 (freeLin a₁ R₀ ![y₀] (DirectSum.of
      (fun l => ((klrRegularModule G₁ ℚ ν₁).shift (a₁ l)).carrier) 0 y₂))) = 1 := by
  rw [freeLin_of, LinearMap.map_smul, smul_eq_mul, map_mul]
  show ev (regularIncl G₁ ℚ ν₁ 2 y₂) * ev (regularIncl G₁ ℚ ν₁ 0 y₀) = 1
  have h0 : ev (regularIncl G₁ ℚ ν₁ 0 y₀) = 1 := ev_y₁
  rw [h0, mul_one, ev_y₂]

/-- `y₀ = x 1` has degree `2` in `R(ν₁){0}`. -/
theorem y₀_mem : y₀ ∈ R₀.grading (a₁ 0) := by
  show y₀ ∈ G₁.klrRegularPart ℚ ν₁ (2 - 0)
  rw [sub_zero]
  exact y₁_mem_two

/-- `freeLift` as a graded map `R(ν₁){2} → R(ν₁){0}` sends the generator to `x 1`. -/
theorem freeLift_gen :
    (freeLift R₀ ![y₀] (fun l => by fin_cases l; exact y₀_mem)).hom
      (DirectSum.of (fun l => ((klrRegularModule G₁ ℚ ν₁).shift (a₁ l)).carrier) 0
        (klrRegularGen G₁ ℚ ν₁)) = y₀ :=
  freeLift_of R₀ ![y₀] _ 0

/-- The cover theorem at `R(ν₁){3}`: it is a quotient of a finite free graded module. -/
theorem freeCover_three :
    ∃ (n : ℕ) (a : Fin n → ℤ) (π : klrFreeMod G₁ ℚ ν₁ a ⟶ klrRegularMod G₁ ℚ ν₁ 3),
      Function.Surjective π.hom.hom :=
  exists_freeCover (klrRegularMod G₁ ℚ ν₁ 3)

/-- The main theorem for sums at `(1, 4)`, `(2)`: `(R(ν₁){1} ⊕ R(ν₁){4}) ⊠ R(ν₁){2}` is
projective. -/
theorem projective_boxProd_free :
    Projective (boxProdMod (klrFreeMod G₁ ℚ ν₁ a₂) (klrFreeMod G₁ ℚ ν₁ a₁)) :=
  projective_boxProd_klrFreeMod ν₁ ν₁ a₂ a₁

/-- `freeBoxLin` computes: with `x_{00} = 1 ⊗ 1` in `R(ν₁){0} ⊠ R(ν₁){0}`, the summand `(0, 0)`
sends `x 1 ⊗ 1` to itself. -/
theorem freeBoxLin_y₀ :
    freeBoxLin ![0] ![0] (R₀.boxProd R₀) (fun _ _ => w₀)
        (DirectSum.lof ℚ (Fin 1) (fun l => ((klrRegularModule G₁ ℚ ν₁).shift
            ((![0] : Fin 1 → ℤ) l)).carrier) 0 y₀ ⊗ₜ[ℚ]
          DirectSum.lof ℚ (Fin 1) (fun l => ((klrRegularModule G₁ ℚ ν₁).shift
            ((![0] : Fin 1 → ℤ) l)).carrier) 0 g₀) =
      (y₀ ⊗ₜ[ℚ] g₀ : (R₀.boxProd R₀).carrier) :=
  (freeBoxLin_of ![0] ![0] (R₀.boxProd R₀) (fun _ _ => w₀) 0 0 y₀ g₀).trans regularBoxLin_y₁

/-- `R(ν₁){3}` as an object of `R(ν₁)-pmod`. -/
abbrev P₃ : G₁.KlrPMod ℚ ν₁ := ⟨klrRegularMod G₁ ℚ ν₁ 3, projective_three⟩

/-- The closing theorem at `P = Q = R(ν₁){3}`: `P ⊠ Q` is projective. -/
theorem boxProd_projective_three : Projective (boxProdMod P₃.obj P₃.obj) :=
  boxProd_projective P₃ P₃

/-- The vector `1 ⊗ 1` of `R(ν₁){3} ⊠ R(ν₁){3}` is not zero: its value under `ev ⊗ ev` is `1`. -/
theorem g₃_tmul_ne_zero :
      (g₃ ⊗ₜ[ℚ] g₃ : ((klrRegularModule G₁ ℚ ν₁).shift 3).carrier ⊗[ℚ]
        ((klrRegularModule G₁ ℚ ν₁).shift 3).carrier) ≠ 0 := by
  intro h
  let evR : ((klrRegularModule G₁ ℚ ν₁).shift 3).carrier →ₗ[ℚ] ℚ :=
    ev.toLinearMap ∘ₗ (regularIncl G₁ ℚ ν₁ 3).restrictScalars ℚ
  let evT : ((klrRegularModule G₁ ℚ ν₁).shift 3).carrier ⊗[ℚ]
      ((klrRegularModule G₁ ℚ ν₁).shift 3).carrier →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ evR evR)
  have hg : ev (regularIncl G₁ ℚ ν₁ 3 g₃) = 1 := ev_klrUnit
  have h1 : evT (g₃ ⊗ₜ[ℚ] g₃) = 1 := by
    rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, hg,
      one_mul]
  have h2 : evT (g₃ ⊗ₜ[ℚ] g₃) = 0 := (congrArg evT h).trans (map_zero evT)
  rw [h1] at h2
  exact one_ne_zero h2

/-- The class `[R(ν₁){3}]` in `K₀(R(ν₁))`. -/
abbrev c₃ : G₁.KlrK0 ℚ ν₁ := QuotientAddGroup.mk (FreeAbelianGroup.of P₃)

end BoxProdRegularSanity

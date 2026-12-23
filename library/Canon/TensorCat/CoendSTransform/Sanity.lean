import Canon.TensorCat.CoendSTransform
import Canon.CategoryTheory.Monoidal.Ribbon.Modular
import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.TensorCat.ThreeModular.Sanity
import Canon.Lemmas.TensorCat.VecG.CoendAntipodeMatrix
import Canon.Lemmas.TensorCat.VecG.FourierMatrix

/-!
# Tests for the S-transformations of the coend

Graded vector spaces of a finite abelian group with pairing `P` of the coend are the model:
`S_-(β)` sends `e_g` to `∑ β_x P(g, x) e_x` and `S_+(β)` uses `P(g, x)⁻¹`
(`sTransformMinus_eq`, `sTransformPlus_eq`).  For `ℤ/3` with `P(g, x) = ω ^ (g x)`:

* `S_-` and `S_+` differ, `S_*` is the chosen one (`sTransformMinus_ne_plus`,
  `sTransformStar_cyclicThree`);
* `α = μ` is a fixed lift (`isFixedIntegralLift_cyclicThree`), there is no other
  (`isFixedIntegralLift_cyclicThree_iff`), and `S_∓` have the entries `± i c ω ^ (± g x)` with
  `c² = 1/3` (`normalizedSTransformMinus_cyclicThree`, `normalizedSTransformPlus_cyclicThree`);
* `S_-(α)` followed by the antipode is `S_+(α)`, and they are inverse up to the scalar
  (`sTransformMinus_comp_antipode_cyclicThree`, `normalized_minus_comp_plus_cyclicThree`).

For `ℤ/3` with the trivial braiding, `e_1` projects to `μ = 1` and is no lift, as the antipode
moves it (`not_isFixedIntegralLift_basis`).

The composites `CategoryTheory.sTransformMinus`, `CategoryTheory.sTransformPlus` of bare data are
the same morphisms (`sTransformMinus_eq_composite`, `sTransformPlus_eq_composite`), and for a coend
inside the category the counit is the map with `ε i_X = ev_X` on every leg of a universal cowedge
(`isCoendCounit_id_iff`).
-/

namespace TensorCat

namespace CoendSTransformSanity

open CategoryTheory MonoidalCategory VecG groupCohomology ThreeModularSanity

/-- The morphism with entries `β_x P(g, x)`. -/
noncomputable def modelMinus {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G]
    [DecidableEq G] (ζ : mulAbelianCocycles₃ G kˣ) (b : G → k) :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  ofMat (Matrix.of fun (g x : G) => b x * (pairingScalar ζ g x : k)) (fun _ _ h => absurd rfl h)

/-- The morphism with entries `β_x P(g, x)⁻¹`. -/
noncomputable def modelPlus {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G]
    [DecidableEq G] (ζ : mulAbelianCocycles₃ G kˣ) (b : G → k) :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  ofMat (Matrix.of fun (g x : G) => b x * (((pairingScalar ζ g x)⁻¹ : kˣ) : k))
    (fun _ _ h => absurd rfl h)

section Composite

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal]
  {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ε : F ⟶ 𝟙_ D} {Ω : F ⊗ F ≅ F ⊗ F}
  (hε : IsCoendCounit ι F i ε) (hΩ : IsCoendMonodromy ι F i Ω.hom) (β : 𝟙_ D ⟶ F)

/-- `S_-(β)` is the composite `CategoryTheory.sTransformMinus` of the bare data. -/
theorem sTransformMinus_eq_composite :
    sTransformMinus ι hε hΩ β = CategoryTheory.sTransformMinus ε Ω β :=
  rfl

/-- `S_+(β)` is the composite `CategoryTheory.sTransformPlus` of the bare data. -/
theorem sTransformPlus_eq_composite :
    sTransformPlus ι hε hΩ β = CategoryTheory.sTransformPlus ε Ω β :=
  rfl

omit [BraidedCategory C] in
/-- For a universal cowedge of `C` itself the counit of the coend is that of the cowedge. -/
theorem isCoendCounit_id_iff (c : Limits.Cowedge (leftDualBifunctor C)) (ε : c.pt ⟶ 𝟙_ C) :
    IsCoendCounit (𝟭 C) c.pt (fun L => c.π L) ε ↔
      Nonempty (Limits.IsColimit c) ∧ ∀ X : C, c.π X ≫ ε = ε_ (ᘁX) X := by
  refine and_congr (isDualCoend_id_iff_isColimit c) (forall_congr' fun X => ?_)
  simp
  rfl

end Composite

section Model

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- `S_-(β)` sends `e_g` to `∑ β_x P(g, x) e_x`. -/
theorem sTransformMinus_eq
    (b : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)) :
    sTransformMinus Φ (isCoendCounit_map Φ h1) (isCoendMonodromy_map Φ h1)
        (Functor.LaxMonoidal.ε Φ ≫ Φ.map b) =
      Φ.map (modelMinus ζ fun x => mat b PUnit.unit x) := by
  rw [sTransformMinus, monodromyIsoMap_hom, fourier_map]
  refine congrArg Φ.map (hom_ext fun g x => ?_)
  rw [coendMonodromyIso, monoIso_hom]
  exact mat_fourier h1 (fun g x => pairingScalar ζ g x) b g x

/-- `S_+(β)` sends `e_g` to `∑ β_x P(g, x)⁻¹ e_x`. -/
theorem sTransformPlus_eq
    (b : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)) :
    sTransformPlus Φ (isCoendCounit_map Φ h1) (isCoendMonodromy_map Φ h1)
        (Functor.LaxMonoidal.ε Φ ≫ Φ.map b) =
      Φ.map (modelPlus ζ fun x => mat b PUnit.unit x) := by
  rw [sTransformPlus, monodromyIsoMap_inv, fourier_map]
  refine congrArg Φ.map (hom_ext fun g x => ?_)
  rw [coendMonodromyIso, monoIso_inv]
  exact mat_fourier h1 (fun g x => (pairingScalar ζ g x)⁻¹) b g x

end Model

section CyclicThree

/-- The scalars of the sum of the basis. -/
noncomputable abbrev μThree :
    𝟙_ (GradedModules ℂ (Multiplicative (ZMod 3))) ⟶
      threeFunctor.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)) :=
  Functor.LaxMonoidal.ε threeFunctor ≫ threeFunctor.map (coendUniform _ cyclicThreeScalar)

theorem counitThree : IsCoendCounit threeFunctor
    (threeFunctor.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
    (fun L => threeFunctor.map (coendι L))
    (threeFunctor.map (coendCounit ℂ cyclicThreeComplex) ≫
      Functor.OplaxMonoidal.η threeFunctor) :=
  isCoendCounit_map threeFunctor cyclicThreeComplex_assoc

theorem monodromyThree : IsCoendMonodromy threeFunctor
    (threeFunctor.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
    (fun L => threeFunctor.map (coendι L)) (monodromyIsoMap threeFunctor).hom :=
  isCoendMonodromy_map threeFunctor cyclicThreeComplex_assoc

/-- **The fixed lifts for `ℤ/3`.**  The projection is the identity, so they are the morphisms `μ` of
the two pairs `(μ, λ)`. -/
theorem isFixedIntegralLift_cyclicThree_iff
    (μ α : 𝟙_ (GradedModules ℂ (Multiplicative (ZMod 3))) ⟶
      threeFunctor.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex))) (l : ℂˣ) :
    IsFixedIntegralLift threeFunctor (twist cyclicThreeComplex) (imagePairing threeFunctor)
        (threeFunctor.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex))))
        μ l (fun L => threeFunctor.map (coendι L)) α ↔
      α = μ ∧ ((μ = μThree ∧ l = cyclicThreeLambda) ∨
        (μ = Functor.LaxMonoidal.ε threeFunctor ≫
          threeFunctor.map (coendUniform _ (-cyclicThreeScalar)) ∧ l = -cyclicThreeLambda)) := by
  rw [IsFixedIntegralLift, isModularIntegral_cyclicThree_iff, CategoryTheory.Functor.map_id,
    Category.comp_id, and_left_comm]
  refine and_congr_right fun hα => and_iff_left_of_imp fun h => ⟨_, _,
    isDualCoendMul_map threeFunctor cyclicThreeComplex_assoc, _,
    isCoendAntipode_map threeFunctor cyclicThreeComplex_assoc, ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, α = Functor.LaxMonoidal.ε threeFunctor ≫
      threeFunctor.map (coendUniform _ c) := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [⟨_, hα.trans h⟩, ⟨_, hα.trans h⟩]
  rw [Category.assoc, ← Functor.map_comp]
  refine congrArg (fun T => _ ≫ threeFunctor.map T) (hom_ext fun u g => ?_)
  let g' : Multiplicative (ZMod 3) := g
  rw [mat_comp_apply, mat_coendUniform]
  change ∑ j : Multiplicative (ZMod 3), c * (if j⁻¹ = g' then (1 : ℂ) else 0) = _
  rw [Finset.sum_eq_single g'⁻¹ (fun j _ hj => by
    rw [if_neg fun h => hj (by rw [← h, inv_inv]), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), inv_inv, if_pos rfl, mul_one]

/-- Example. For `ℤ/3` the morphism `μ` is a fixed lift of itself. -/
theorem isFixedIntegralLift_cyclicThree :
    IsFixedIntegralLift threeFunctor (twist cyclicThreeComplex) (imagePairing threeFunctor)
      (threeFunctor.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex))))
      μThree cyclicThreeLambda (fun L => threeFunctor.map (coendι L)) μThree :=
  (isFixedIntegralLift_cyclicThree_iff _ _ _).2 ⟨rfl, .inl ⟨rfl, rfl⟩⟩

/-- Non-example. `S_-(e_1)` and `S_+(e_1)` differ for `ℤ/3`. -/
theorem sTransformMinus_ne_plus :
    sTransformMinus threeFunctor counitThree monodromyThree
        (Functor.LaxMonoidal.ε threeFunctor ≫
          threeFunctor.map (coendBasis ℂ cyclicThreeComplex (Multiplicative.ofAdd 1))) ≠
      sTransformPlus threeFunctor counitThree monodromyThree
        (Functor.LaxMonoidal.ε threeFunctor ≫
          threeFunctor.map (coendBasis ℂ cyclicThreeComplex (Multiplicative.ofAdd 1))) := by
  intro h
  rw [sTransformMinus_eq threeFunctor cyclicThreeComplex_assoc,
    sTransformPlus_eq threeFunctor cyclicThreeComplex_assoc] at h
  let a : (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)).ι :=
    (Multiplicative.ofAdd (1 : ZMod 3) : Multiplicative (ZMod 3))
  have h' := congrArg (fun T => mat T a a) (threeFunctor.map_injective h)
  change (if Multiplicative.ofAdd (1 : ZMod 3) = Multiplicative.ofAdd 1 then (1 : ℂ) else 0) *
      (pairingScalar cyclicThreeComplex (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂ) =
    (if Multiplicative.ofAdd (1 : ZMod 3) = Multiplicative.ofAdd 1 then (1 : ℂ) else 0) *
      (((pairingScalar cyclicThreeComplex (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1))⁻¹ : ℂˣ) : ℂ) at h'
  rw [if_pos rfl, one_mul, one_mul, Units.val_inv_eq_inv_val,
    pairingScalar_cyclicThreeComplex] at h'
  norm_num [show (1 : ZMod 3).val = 1 from rfl] at h'
  have h2 : cubeRootUnit ^ 2 = cubeRootUnit ^ 0 := by
    apply Units.ext
    rw [pow_two, pow_zero, Units.val_mul, Units.val_one]
    nth_rewrite 1 [h']
    exact inv_mul_cancel₀ (Units.ne_zero _)
  rw [cubeRootUnit_pow_eq_pow_iff] at h2
  revert h2
  decide

/-- The shorthand `S_*` is `S_+` or `S_-` as chosen, with the entries of the chosen one. -/
theorem sTransformStar_cyclicThree
    (b : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)) ⟶
      coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)) :
    sTransformStar threeFunctor true counitThree monodromyThree
        (Functor.LaxMonoidal.ε threeFunctor ≫ threeFunctor.map b) =
      threeFunctor.map (modelPlus _ fun x => mat b PUnit.unit x) ∧
    sTransformStar threeFunctor false counitThree monodromyThree
        (Functor.LaxMonoidal.ε threeFunctor ≫ threeFunctor.map b) =
      threeFunctor.map (modelMinus _ fun x => mat b PUnit.unit x) :=
  ⟨sTransformPlus_eq threeFunctor cyclicThreeComplex_assoc b,
    sTransformMinus_eq threeFunctor cyclicThreeComplex_assoc b⟩

/-- For `ℤ/3` the normalised `S_-` has the entries `-i c ω ^ (g x)`. -/
theorem normalizedSTransformMinus_cyclicThree :
    normalizedSTransformMinus threeFunctor isFixedIntegralLift_cyclicThree counitThree
        monodromyThree =
      threeFunctor.map (modelMinus _ fun _ => -Complex.I * cyclicThreeScalar) := by
  rw [normalizedSTransformMinus, scalarTimes,
    sTransformMinus_eq threeFunctor cyclicThreeComplex_assoc,
    scalar_map cyclicThreeComplex_assoc]
  refine congrArg threeFunctor.map (hom_ext fun g x => ?_)
  rw [mat_smul_apply, Units.val_inv_eq_inv_val]
  change Complex.I⁻¹ * (cyclicThreeScalar * _) = -Complex.I * cyclicThreeScalar * _
  rw [Complex.inv_I, mul_assoc]

/-- For `ℤ/3` the normalised `S_+` has the entries `i c ω ^ (-g x)`. -/
theorem normalizedSTransformPlus_cyclicThree :
    normalizedSTransformPlus threeFunctor isFixedIntegralLift_cyclicThree counitThree
        monodromyThree =
      threeFunctor.map (modelPlus _ fun _ => Complex.I * cyclicThreeScalar) := by
  rw [normalizedSTransformPlus, scalarTimes,
    sTransformPlus_eq threeFunctor cyclicThreeComplex_assoc,
    scalar_map cyclicThreeComplex_assoc]
  refine congrArg threeFunctor.map (hom_ext fun g x => ?_)
  rw [mat_smul_apply]
  change Complex.I * (cyclicThreeScalar * _) = Complex.I * cyclicThreeScalar * _
  rw [mul_assoc]

/-- Property. `S_-(α)` followed by the antipode is `S_+(α)`. -/
theorem sTransformMinus_comp_antipode_cyclicThree :
    sTransformMinus threeFunctor counitThree monodromyThree μThree ≫
        threeFunctor.map (coendAntipode cyclicThreeComplex).hom =
      sTransformPlus threeFunctor counitThree monodromyThree μThree := by
  rw [μThree, sTransformMinus_eq threeFunctor cyclicThreeComplex_assoc,
    sTransformPlus_eq threeFunctor cyclicThreeComplex_assoc, ← Functor.map_comp]
  refine congrArg threeFunctor.map (hom_ext fun (g : Multiplicative (ZMod 3)) x => ?_)
  let x' : Multiplicative (ZMod 3) := x
  rw [mat_comp_apply]
  change ∑ j : Multiplicative (ZMod 3),
      (cyclicThreeScalar * (pairingScalar cyclicThreeComplex g j : ℂ)) *
        (if j⁻¹ = x' then (1 : ℂ) else 0) =
    cyclicThreeScalar * (((pairingScalar cyclicThreeComplex g x')⁻¹ : ℂˣ) : ℂ)
  rw [Finset.sum_eq_single x'⁻¹ (fun j _ hj => by
    rw [if_neg fun h => hj (by rw [← h, inv_inv]), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), inv_inv, if_pos rfl, mul_one]
  congr 1
  rw [Units.val_inv_eq_inv_val, pairingScalar_cyclicThreeComplex, pairingScalar_cyclicThreeComplex,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Units.val_mul, ← pow_add, Units.val_eq_one, ← pow_zero cubeRootUnit,
    cubeRootUnit_pow_eq_pow_iff]
  have key : ∀ a b : Multiplicative (ZMod 3),
      a.toAdd.val * (b⁻¹).toAdd.val + a.toAdd.val * b.toAdd.val ≡ 0 [MOD 3] := by decide
  exact key g x

/-- Property. In this perfect category `S_-` and `S_+` are inverse to each other. -/
theorem normalized_minus_comp_plus_cyclicThree :
    normalizedSTransformMinus threeFunctor isFixedIntegralLift_cyclicThree counitThree
        monodromyThree ≫
      normalizedSTransformPlus threeFunctor isFixedIntegralLift_cyclicThree counitThree
        monodromyThree = 𝟙 _ := by
  rw [normalizedSTransformMinus_cyclicThree, normalizedSTransformPlus_cyclicThree,
    ← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  refine congrArg threeFunctor.map (hom_ext fun g x => ?_)
  rw [mat_comp_apply, mat_id_apply]
  let g' : Multiplicative (ZMod 3) := g
  let x' : Multiplicative (ZMod 3) := x
  change ∑ j : Multiplicative (ZMod 3),
      (-Complex.I * cyclicThreeScalar * (pairingScalar cyclicThreeComplex g' j : ℂ)) *
        (Complex.I * cyclicThreeScalar * (((pairingScalar cyclicThreeComplex j x')⁻¹ : ℂˣ) : ℂ)) =
    if g' = x' then (1 : ℂ) else 0
  have hinv : ∀ a b : Multiplicative (ZMod 3),
      (((pairingScalar cyclicThreeComplex a b)⁻¹ : ℂˣ) : ℂ) =
        (cubeRootUnit : ℂ) ^ (2 * (a.toAdd.val * b.toAdd.val)) := fun a b => by
    rw [Units.val_inv_eq_inv_val, pairingScalar_cyclicThreeComplex]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, show ∀ n : ℕ, n + 2 * n = 3 * n from fun n => by omega, pow_mul,
      ← Units.val_pow_eq_pow_val, cubeRootUnit_pow_three, Units.val_one, one_pow]
  simp only [hinv, pairingScalar_cyclicThreeComplex]
  have hc := cyclicThreeScalar_sq
  have hs := one_add_cubeRootUnit_add_sq
  have h3 : (cubeRootUnit : ℂ) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, cubeRootUnit_pow_three, Units.val_one]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hall : ∀ g : Multiplicative (ZMod 3), g = Multiplicative.ofAdd 0 ∨
      g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 2 := by decide
  rw [show (Finset.univ : Finset (Multiplicative (ZMod 3))) =
      {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  generalize g' = p, x' = q
  rcases hall p with rfl | rfl | rfl <;> rcases hall q with rfl | rfl | rfl <;>
    simp only [toAdd_ofAdd, show (0 : ZMod 3).val = 0 from rfl,
      show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl] <;>
    norm_num [show (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 by decide,
      show (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 2 by decide] <;>
    ring_nf <;> simp only [hI] <;>
    grind

end CyclicThree

section NonExample

/-- The functor of graded vector spaces of `ℤ/3` with the trivial braiding. -/
noncomputable abbrev symFunctor :
    VecG ℂ (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ)) ⥤
      GradedModules ℂ (Multiplicative (ZMod 3)) :=
  gradedModules

noncomputable instance : symFunctor.Monoidal := gradedModulesMonoidal fun _ _ _ => rfl

/-- Non-example. With the trivial braiding on `ℤ/3` the basis vector of degree `1` projects to
`μ = 1`; it is no fixed lift, as the antipode moves it. -/
theorem not_isFixedIntegralLift_basis :
    ¬ IsFixedIntegralLift (k := ℂ) symFunctor (Iso.refl _) (imagePairing symFunctor)
      (symFunctor.map (coendSum ℂ 1))
      (Functor.LaxMonoidal.ε symFunctor ≫ symFunctor.map ((1 : ℂ) • 𝟙 _)) 1
      (fun L => symFunctor.map (coendι L))
      (Functor.LaxMonoidal.ε symFunctor ≫
        symFunctor.map (coendBasis ℂ 1 (Multiplicative.ofAdd (1 : ZMod 3)))) := by
  rintro ⟨-, -, hF, m, hm, a, ha, hfix⟩
  obtain rfl := eq_map_coendMul symFunctor (fun _ _ _ => rfl) hm
  obtain ⟨a₀, rfl⟩ := symFunctor.map_surjective a
  rw [Category.assoc, ← Functor.map_comp] at hfix
  have hx := symFunctor.map_injective ((cancel_epi _).1 hfix)
  have ha' : IsCoendAntipode (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))))
      (isDualCoendMul_coendMul _ (fun _ _ _ => rfl) isDualCoend_coendObj) a₀ :=
    isCoendAntipode_of_map symFunctor (fun _ _ _ => rfl) ha
  obtain rfl := (isCoendAntipode_iff _ (fun _ _ _ => rfl) _ _).1 ha'
  have h := congrArg (fun T => mat T PUnit.unit (Multiplicative.ofAdd (1 : ZMod 3))) hx
  change ∑ j : Multiplicative (ZMod 3), (if j = Multiplicative.ofAdd 1 then (1 : ℂ) else 0) *
      (if j⁻¹ = Multiplicative.ofAdd 1 then (1 : ℂ) else 0) =
    if Multiplicative.ofAdd (1 : ZMod 3) = Multiplicative.ofAdd 1 then 1 else 0 at h
  rw [Finset.sum_eq_single (Multiplicative.ofAdd (1 : ZMod 3))
    (fun j _ hj => by rw [if_neg hj, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul] at h
  change (if (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 then (1 : ℂ) else 0) =
    if Multiplicative.ofAdd (1 : ZMod 3) = Multiplicative.ofAdd 1 then 1 else 0 at h
  rw [if_neg (by decide), if_pos rfl] at h
  exact zero_ne_one h

end NonExample

end CoendSTransformSanity

end TensorCat

import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.FiniteField

open CategoryTheory MonoidalCategory MeasureTheory

noncomputable section

universe u

namespace CategoryTheory.Functor

variable (G : CommRingCat.{u} ⥤ GrpCat.{u}) {K A : CommRingCat.{u}} (ι : K ⟶ A)

/-- For `K = A`, `[G]` is a point: the automorphic functions are the constants. -/
theorem automorphicFunctions_id_iff (E : Type*) [Field E] (f : G.obj A → E) :
    f ∈ G.automorphicFunctions (𝟙 A) E ↔ ∀ g, f g = f 1 := by
  refine ⟨fun hf g => by simpa using hf g 1, fun hf γ g => ?_⟩
  rw [hf ((G.map (𝟙 A)).hom γ * g), hf g]

/-- The indicator of a left coset `G(K) d` is an automorphic function (a function on
`G(K)\G(A)`, not on `G(A)/G(K)`). -/
theorem indicator_leftCoset_mem (E : Type*) [Field E] (d : G.obj A) :
    Set.indicator {g | ∃ γ, g = (G.map ι).hom γ * d} (1 : G.obj A → E) ∈
      G.automorphicFunctions ι E := by
  rw [mem_automorphicFunctions]
  intro γ g
  have h : (G.map ι).hom γ * g ∈ {g | ∃ γ, g = (G.map ι).hom γ * d} ↔
      g ∈ {g | ∃ γ, g = (G.map ι).hom γ * d} := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨γ', h⟩ => ⟨γ⁻¹ * γ', by
      rw [_root_.map_mul, _root_.map_inv, mul_assoc, ← h, inv_mul_cancel_left]⟩,
      fun ⟨γ', h⟩ => ⟨γ * γ', by rw [h, _root_.map_mul, mul_assoc]⟩⟩
  by_cases hg : g ∈ {g | ∃ γ, g = (G.map ι).hom γ * d}
  · simp only [Set.indicator_of_mem hg, Set.indicator_of_mem (h.2 hg), Pi.one_apply]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt h.1 hg)]

/-- The kernel is a function on `[G] × [G]`: `K_f(γ x, γ' y) = K_f(x, y)` for `γ, γ' ∈ G(K)`. -/
theorem automorphicKernel_map_mul (f : G.obj A → ℂ) (γ γ' : G.obj K) (x y : G.obj A) :
    G.automorphicKernel ι f ((G.map ι).hom γ * x) ((G.map ι).hom γ' * y) =
      G.automorphicKernel ι f x y := by
  unfold automorphicKernel
  rw [← ((Equiv.mulLeft γ).trans (Equiv.mulRight γ'⁻¹)).tsum_eq]
  congr 1
  funext ε
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, _root_.map_mul,
    _root_.map_inv, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- `K_{f ∘ inv}(x, y) = K_f(y, x)`: the adjoint of convolution by `f` is convolution by
`f(g⁻¹)`. -/
theorem automorphicKernel_comp_inv (f : G.obj A → ℂ) (x y : G.obj A) :
    G.automorphicKernel ι (fun g => f g⁻¹) x y = G.automorphicKernel ι f y x := by
  unfold automorphicKernel
  rw [← (Equiv.inv (G.obj K)).tsum_eq]
  congr 1
  funext γ
  simp only [Equiv.inv_apply, _root_.map_inv, mul_inv_rev, inv_inv, mul_assoc]

/-- Against the Dirac measure at `a`, the trace is the diagonal value `K_f(a, a)`. -/
theorem traceFormula_dirac [MeasurableSpace (G.obj A)] [MeasurableSingletonClass (G.obj A)]
    (f : G.obj A → ℂ) (a : G.obj A) :
    G.traceFormula ι (Measure.dirac a) Set.univ f = G.automorphicKernel ι f a a := by
  rw [traceFormula, Measure.restrict_univ, integral_dirac]

/-- The trace at a point of `[G]` does not depend on its representative in `G(A)`. -/
theorem traceFormula_dirac_translate [MeasurableSpace (G.obj A)]
    [MeasurableSingletonClass (G.obj A)] (f : G.obj A → ℂ) (γ : G.obj K) (a : G.obj A) :
    G.traceFormula ι (Measure.dirac ((G.map ι).hom γ * a)) Set.univ f =
      G.traceFormula ι (Measure.dirac a) Set.univ f := by
  rw [traceFormula_dirac, traceFormula_dirac, automorphicKernel_map_mul]

end CategoryTheory.Functor

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {E : Type*} [Field E]
  {W : Type*} [Group W]

/-- `f_σ(O_X) = 1`: the stalk of `Aut_E` at the trivial bundle is the trivial line. -/
theorem rankOneHeckeEigenfunction_zero (σ : W →* Eˣ) (frob : Place k F → W) :
    rankOneHeckeEigenfunction σ frob 0 = 1 := by
  simp only [rankOneHeckeEigenfunction, Finsupp.prod_zero_index, Units.val_one]

/-- The Hecke eigen-property `f_σ(L(x)) = σ(Fr_x) f_σ(L)`. -/
theorem rankOneHeckeEigenfunction_add_single (σ : W →* Eˣ) (frob : Place k F → W)
    (D : Place k F →₀ ℤ) (x : Place k F) :
    rankOneHeckeEigenfunction σ frob (D + Finsupp.single x 1) =
      (σ (frob x) : E) * rankOneHeckeEigenfunction σ frob D := by
  unfold rankOneHeckeEigenfunction
  rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
    Finsupp.prod_single_index (zpow_zero _), zpow_one, Units.val_mul, mul_comm]

/-- For the trivial character (`E` trivial, `Aut_E` constant) `f_σ = 1`. -/
theorem rankOneHeckeEigenfunction_trivial (frob : Place k F → W) (D : Place k F →₀ ℤ) :
    rankOneHeckeEigenfunction (1 : W →* Eˣ) frob D = 1 := by
  simp only [rankOneHeckeEigenfunction, MonoidHom.one_apply, one_zpow, Finsupp.prod_fun_one,
    Units.val_one]

end FunctionField

/-- For the trivial character the line is the invariants `S^A` (the structure sheaf). -/
theorem MonoidHom.mem_characterLine_one {A : Type*} {R S : Type u} [Group A] [CommRing R]
    [CommRing S] [Algebra R S] (ρ : A →* (S ≃ₐ[R] S)) (s : S) :
    s ∈ ρ.characterLine 1 ↔ ∀ a, ρ a s = s := by
  simp only [MonoidHom.mem_characterLine, Pi.one_apply, Units.val_one, one_smul]

/-- A nontrivial character of a trivially acting group has zero isotypic part. -/
theorem MonoidHom.characterLine_id_eq_bot :
    (1 : ℚˣ →* (ℚ ≃ₐ[ℚ] ℚ)).characterLine (fun a => a) = ⊥ := by
  ext s
  simp only [MonoidHom.mem_characterLine, MonoidHom.one_apply, AlgEquiv.one_apply,
    Submodule.mem_bot, smul_eq_mul]
  refine ⟨fun h => ?_, fun h a => by rw [h, mul_zero]⟩
  have := h (Units.mk0 2 two_ne_zero)
  rw [Units.val_mk0] at this
  linarith

namespace GeometricLanglands

/-- The trivial `Z(G)`-torsor gives the structure sheaf: the line of `P = 1` is `S^A`. -/
theorem mem_electricFluxLine_one {A Z R S : Type u} [Group A] [CommGroup Z] [CommRing R]
    [CommRing S] [Algebra R S] (ρ : A →* (S ≃ₐ[R] S)) (w : Z →* A →* Rˣ) (s : S) :
    s ∈ electricFluxLine ρ w 1 ↔ ∀ a, ρ a s = s := by
  simp only [electricFluxLine, map_one, MonoidHom.mem_characterLine, MonoidHom.one_apply,
    Units.val_one, one_smul]

/-- A torsor pairing nontrivially under the Weil pairing gives a line other than `O`: here
`Z = Hom(ℚ^×, ℚ^×)`, `w = id`, `P = id`, trivial cover, and the line is `0`. -/
theorem electricFluxLine_eq_bot :
    electricFluxLine (1 : ℚˣ →* (ℚ ≃ₐ[ℚ] ℚ)) (MonoidHom.id (ℚˣ →* ℚˣ)) (MonoidHom.id ℚˣ) = ⊥ := by
  ext s
  simp only [electricFluxLine, MonoidHom.mem_characterLine, MonoidHom.id_apply,
    MonoidHom.one_apply, AlgEquiv.one_apply, Submodule.mem_bot, smul_eq_mul]
  refine ⟨fun h => ?_, fun h a => by rw [h, mul_zero]⟩
  have := h (Units.mk0 2 two_ne_zero)
  rw [Units.val_mk0] at this
  linarith

/-- Acting by `P` on the unit `O_{Loc}` gives the electric flux line `L_P`. -/
theorem electricFluxAction_obj_unit {A Z R S : Type u} [Group A] [CommGroup Z] [CommRing R]
    [CommRing S] [Algebra R S] (ρ : A →* (S ≃ₐ[R] S)) (w : Z →* A →* Rˣ) (P : Z) :
    Nonempty ((electricFluxAction ρ w P).obj (𝟙_ (ModuleCat.{u} R)) ≅
      ModuleCat.of R (electricFluxLine ρ w P)) :=
  ⟨MonoidalCategory.rightUnitor _⟩

/-- For the trivial cover, the trivial torsor acts on `O_{Loc}` as the identity: `L_1 ≅ O`. -/
theorem electricFluxAction_one_obj_unit {A Z R : Type u} [Group A] [CommGroup Z] [CommRing R]
    (w : Z →* A →* Rˣ) :
    Nonempty ((electricFluxAction (1 : A →* (R ≃ₐ[R] R)) w 1).obj (𝟙_ (ModuleCat.{u} R)) ≅
      ModuleCat.of R R) := by
  have h : electricFluxLine (1 : A →* (R ≃ₐ[R] R)) w 1 = ⊤ :=
    Submodule.eq_top_iff'.2 fun s => (mem_electricFluxLine_one _ _ s).2 fun a => rfl
  exact ⟨MonoidalCategory.rightUnitor _ ≪≫
    ((LinearEquiv.ofEq _ _ h).trans Submodule.topEquiv).toModuleIso⟩

/-- The trivial `Z/2`-bundle gives the structure sheaf: the line of `P = 0` is `S^H`. -/
theorem mem_doubleCoverLine_zero {H R S : Type u} [AddCommGroup H] [CommRing R] [CommRing S]
    [Algebra R S] (ρ : Multiplicative H →* (S ≃ₐ[R] S)) (cup : H →+ H →+ ZMod 2) (s : S) :
    s ∈ doubleCoverLine ρ cup 0 ↔ ∀ a, ρ a s = s := by
  simp only [doubleCoverLine, map_zero, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero,
    MonoidHom.mem_characterLine, Units.val_one, one_smul, Multiplicative.forall]

/-- `H = Z/2` with the pairing `⟨a, b⟩ = ab`, trivial cover: `P = 1` gives the sign character,
whose line is `0`. -/
theorem doubleCoverLine_eq_bot :
    doubleCoverLine (1 : Multiplicative (ZMod 2) →* (ℚ ≃ₐ[ℚ] ℚ)) AddMonoidHom.mul 1 = ⊥ := by
  ext s
  simp only [doubleCoverLine, MonoidHom.mem_characterLine, MonoidHom.one_apply,
    AlgEquiv.one_apply, Submodule.mem_bot]
  refine ⟨fun h => ?_, fun h a => by rw [h, smul_zero]⟩
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have := h (Multiplicative.ofAdd 1)
  simp only [AddMonoidHom.mul_apply, toAdd_ofAdd, mul_one, h1, pow_one, Units.val_neg,
    Units.val_one, neg_smul, one_smul] at this
  linarith

end GeometricLanglands

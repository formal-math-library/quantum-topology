import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Comparison


noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.A2Pentagon

open LatticeSeed

section General

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

theorem xMutation_basis (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I)
    (hk : k ∉ s.frozen) (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K)))
    (i : I) : s.xMutation k hk x hx ((s.mutate k hk).basis i) = .ofMul (if i = k then
      (x (s.basis k)).toMul⁻¹ else (x (s.basis i)).toMul * (if 0 < ⌊s.toSeed.ε i k⌋ then
        (x (s.basis k)).toMul⁻¹ * hx.unit else hx.unit) ^ (-⌊s.toSeed.ε i k⌋)) := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe]
  exact Module.Basis.constr_basis _ _ _ _

theorem aMutation_basis (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I)
    (hk : k ∉ s.frozen) (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) (i : I) :
    s.aMutation k hk a ha ((s.mutate k hk).quasidualBasis i) = .ofMul (if i = k then
      (a (s.quasidualBasis k)).toMul⁻¹ * ha.unit else (a (s.quasidualBasis i)).toMul) := by
  simp only [aMutation, LinearMap.toAddMonoidHom_coe]
  exact Module.Basis.constr_basis _ _ _ _

end General


def seed : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -1, 0]
  ε_int i j _ := by fin_cases i <;> fin_cases j <;> simp <;> exact ⟨_, rfl⟩
  d := ![1, 1]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

abbrev lattice : LatticeSeed (Fin 2) (Fin 2 → ℤ) := seed.toLatticeSeed

theorem one_not_frozen : (1 : Fin 2) ∉ lattice.frozen := fun h => h

theorem form_basis (a b : Fin 2) :
    lattice.form (lattice.basis a) (lattice.basis b) =
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [seed, Seed.toLatticeSeed, Fin.sum_univ_two]

theorem ε_zero_one : lattice.toSeed.ε 0 1 = 1 := by
  simp [LatticeSeed.toSeed, seed, Seed.toLatticeSeed]

theorem ε_one_zero : lattice.toSeed.ε 1 0 = -1 := by
  simp [LatticeSeed.toSeed, seed, Seed.toLatticeSeed]

def swap : (lattice.mutate 1 one_not_frozen).Iso lattice where
  σ := Equiv.swap 0 1
  frozen_iff _ := Iff.rfl
  d_eq a := by fin_cases a <;> rfl
  form_eq a b := by
    fin_cases a <;> fin_cases b <;> simp [mutate, form_basis, ε_zero_one]

def step : lattice.ClusterTransformation lattice :=
  (Quiver.Path.nil.cons
    (ClusterStep.mutate 1 one_not_frozen : lattice ⟶ lattice.mutate 1 one_not_frozen)).cons
    (ClusterStep.iso swap : lattice.mutate 1 one_not_frozen ⟶ lattice)

def pentagon : lattice.ClusterTransformation lattice :=
  (((step.comp step).comp step).comp step).comp step


theorem step_xMap_spec {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (step.toriMap K).1 x = some y) : ∃ v : Kˣ,
      (v : K) = ((x (lattice.basis 1)).toMul⁻¹ : Kˣ) + 1 ∧
      (y (lattice.basis 0)).toMul = (x (lattice.basis 1)).toMul⁻¹ ∧
      (y (lattice.basis 1)).toMul⁻¹ = (x (lattice.basis 0)).toMul⁻¹ * v := by
  simp only [step, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.xMap, Option.some.injEq] at h
  subst h
  refine ⟨(x (lattice.basis 1)).toMul⁻¹ * h1.unit, ?_, ?_, ?_⟩
  · rw [Units.val_mul, h1.unit_spec, mul_add, mul_one, Units.inv_mul, add_comm]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : swap.σ.symm 0 = 1 := rfl
    rw [this, xMutation_basis]
    simp
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : swap.σ.symm 1 = 0 := rfl
    rw [this, xMutation_basis, ε_zero_one]
    simp [mul_comm]

theorem exchangeExponent_one (j : Fin 2) :
    lattice.toSeed.exchangeExponent 1 (Seed.integral_row one_not_frozen) j = if j = 0 then -1 else 0 := by
  have h := lattice.toSeed.exchangeExponent_cast 1 (Seed.integral_row one_not_frozen) j
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
  · simp only [ε_one_zero] at h; simp only [if_pos]; exact_mod_cast h
  · have : lattice.toSeed.ε 1 1 = 0 := by simp [LatticeSeed.toSeed, seed, Seed.toLatticeSeed]
    simp only [this] at h; simp only [if_neg (by decide : (1 : Fin 2) ≠ 0)]; exact_mod_cast h

theorem step_aMap_spec {K : Type} [CommRing K] (a b : lattice.quasidualLattice →+ Additive Kˣ)
    (h : (step.toriMap K).2 a = some b) : ∃ u : Kˣ,
      (u : K) = ((a (lattice.quasidualBasis 0)).toMul : K) + 1 ∧
      (b (lattice.quasidualBasis 0)).toMul = (a (lattice.quasidualBasis 1)).toMul⁻¹ * u ∧
      (b (lattice.quasidualBasis 1)).toMul = (a (lattice.quasidualBasis 0)).toMul := by
  simp only [step, ClusterTransformation.toriMap, Option.bind, ClusterStep.aMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.aMap, Option.some.injEq] at h
  subst h
  refine ⟨h1.unit, ?_, ?_, ?_⟩
  · rw [h1.unit_spec]
    simp [Seed.aPlus, Seed.aMinus, exchangeExponent_one, add_comm]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : swap.σ.symm 0 = 1 := rfl
    rw [this, aMutation_basis]
    simp
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : swap.σ.symm 1 = 0 := rfl
    rw [this, aMutation_basis]
    simp

theorem lyness_five {K : Type} [CommRing K] (a b u1 u2 u3 u4 u5 : Kˣ)
    (hu1 : (u1 : K) = b + 1) (hu2 : (u2 : K) = ((a⁻¹ * u1 : Kˣ) : K) + 1)
    (hu3 : (u3 : K) = ((b⁻¹ * u2 : Kˣ) : K) + 1)
    (hu4 : (u4 : K) = (((a⁻¹ * u1)⁻¹ * u3 : Kˣ) : K) + 1)
    (hu5 : (u5 : K) = (((b⁻¹ * u2)⁻¹ * u4 : Kˣ) : K) + 1) :
    (b⁻¹ * u2)⁻¹ * u4 = a ∧ ((a⁻¹ * u1)⁻¹ * u3)⁻¹ * u5 = b := by
  simp only [mul_inv_rev, inv_inv, Units.val_mul] at hu2 hu3 hu4 hu5
  have ea : (a : K) * ↑a⁻¹ = 1 := Units.mul_inv a
  have eb : (b : K) * ↑b⁻¹ = 1 := Units.mul_inv b
  have e1 : (↑u1⁻¹ : K) * u1 = 1 := Units.inv_mul u1
  have e2 : (↑u2⁻¹ : K) * u2 = 1 := Units.inv_mul u2
  have hE : (a : K) * u2 = 1 + a + b := by
    linear_combination a * hu2 + u1 * ea + hu1
  have hF : (a : K) * b * u3 = u1 * (1 + a) := by
    linear_combination a * b * hu3 + a * u2 * eb + hE - (1 + a) * hu1
  have hD : b * u4 = a * u2 := Units.ext <| by
    simp only [Units.val_mul]
    linear_combination b * hu4 + ↑u1⁻¹ * hF + (1 + a) * e1 - hE
  have hD' : (b : K) * u4 = a * u2 := by rw [← Units.val_mul, hD, Units.val_mul]
  have hG : (u5 : K) = a + 1 := by
    linear_combination hu5 + ↑u2⁻¹ * hD' + a * e2
  have key : u1 * u5 = a * b * u3 := Units.ext <| by
    simp only [Units.val_mul]
    linear_combination u1 * hG - hF
  rw [eq_inv_mul_of_mul_eq hD, eq_inv_mul_of_mul_eq key]
  constructor <;> simp [mul_comm, mul_assoc, mul_left_comm]

theorem toriMap_fst_comp_step {K : Type} [CommRing K]
    (c : lattice.ClusterTransformation lattice) :
    (ClusterTransformation.toriMap K (c.comp step)).1 =
      fun x => ((c.toriMap K).1 x).bind (step.toriMap K).1 := by
  funext x
  simp only [step, Quiver.Path.comp_cons, Quiver.Path.comp_nil,
    ClusterTransformation.toriMap, Option.bind_assoc, Option.bind_some]

theorem toriMap_snd_comp_step {K : Type} [CommRing K]
    (c : lattice.ClusterTransformation lattice) :
    (ClusterTransformation.toriMap K (c.comp step)).2 =
      fun x => ((c.toriMap K).2 x).bind (step.toriMap K).2 := by
  funext x
  simp only [step, Quiver.Path.comp_cons, Quiver.Path.comp_nil,
    ClusterTransformation.toriMap, Option.bind_assoc, Option.bind_some]

theorem xPoint_ext {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h0 : (y (lattice.basis 0)).toMul = (x (lattice.basis 0)).toMul)
    (h1 : (y (lattice.basis 1)).toMul = (x (lattice.basis 1)).toMul) : y = x := by
  apply AddMonoidHom.toIntLinearMap_injective
  refine lattice.basis.ext fun i => ?_
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · exact h0
  · exact h1

theorem aPoint_ext {K : Type} [CommRing K] (x y : lattice.quasidualLattice →+ Additive Kˣ)
    (h0 : (y (lattice.quasidualBasis 0)).toMul = (x (lattice.quasidualBasis 0)).toMul)
    (h1 : (y (lattice.quasidualBasis 1)).toMul = (x (lattice.quasidualBasis 1)).toMul) :
    y = x := by
  apply AddMonoidHom.toIntLinearMap_injective
  refine lattice.quasidualBasis.ext fun i => ?_
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · exact h0
  · exact h1


theorem pentagon_isTrivial : pentagon.IsTrivial := by
  intro K _
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · rw [pentagon, toriMap_fst_comp_step, toriMap_fst_comp_step,
      toriMap_fst_comp_step, toriMap_fst_comp_step] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x4, ⟨x3, ⟨x2, ⟨x1, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨u1, hu1, h10, h11⟩ := step_xMap_spec _ _ h1
    obtain ⟨u2, hu2, h20, h21⟩ := step_xMap_spec _ _ h2
    obtain ⟨u3, hu3, h30, h31⟩ := step_xMap_spec _ _ h3
    obtain ⟨u4, hu4, h40, h41⟩ := step_xMap_spec _ _ h4
    obtain ⟨u5, hu5, h50, h51⟩ := step_xMap_spec _ _ h5
    obtain ⟨k0, k1⟩ := lyness_five (x (lattice.basis 0)).toMul (x (lattice.basis 1)).toMul⁻¹
      u1 u2 u3 u4 u5 hu1 (by rw [hu2, h11]) (by rw [hu3, h21, h10])
      (by rw [hu4, h31, h20, h11]) (by rw [hu5, h41, h30, h21, h10])
    refine xPoint_ext _ _ ?_ ?_
    · rw [h50, h41, h30, h21, h10]; exact k0
    · rw [← inv_inj, h51, h40, h31, h20, h11]; exact k1
  · rw [pentagon, toriMap_snd_comp_step, toriMap_snd_comp_step,
      toriMap_snd_comp_step, toriMap_snd_comp_step] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x4, ⟨x3, ⟨x2, ⟨x1, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨u1, hu1, h10, h11⟩ := step_aMap_spec _ _ h1
    obtain ⟨u2, hu2, h20, h21⟩ := step_aMap_spec _ _ h2
    obtain ⟨u3, hu3, h30, h31⟩ := step_aMap_spec _ _ h3
    obtain ⟨u4, hu4, h40, h41⟩ := step_aMap_spec _ _ h4
    obtain ⟨u5, hu5, h50, h51⟩ := step_aMap_spec _ _ h5
    obtain ⟨k0, k1⟩ := lyness_five (a (lattice.quasidualBasis 1)).toMul
      (a (lattice.quasidualBasis 0)).toMul u1 u2 u3 u4 u5 hu1 (by rw [hu2, h10])
      (by rw [hu3, h20, h11]) (by rw [hu4, h30, h21, h10]) (by rw [hu5, h40, h31, h20, h11])
    refine aPoint_ext _ _ ?_ ?_
    · rw [h50, h41, h30, h21, h10]; exact k1
    · rw [h51, h40, h31, h20, h11]; exact k0


def base : ClusterModularGroupoid.Component lattice :=
  ⟨⟨⟨lattice⟩⟩, rfl⟩

def stepHom : base ⟶ base :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath step)))

theorem stepHom_pow_five : stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom = 𝟙 base := by
  refine ObjectProperty.hom_ext _ ?_
  have h := (CategoryTheory.Quotient.sound _ (TrivialHomRel.of _ pentagon_isTrivial)).trans
    (CategoryTheory.Functor.map_id _ _)
  simp only [pentagon, Prefunctor.mapPath_comp, composePath_comp, Functor.map_comp,
    Category.assoc] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
  exact h

theorem map_pow_five {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X : C} (f : X ⟶ X)
    (h : f ≫ f ≫ f ≫ f ≫ f = 𝟙 X) : F.map (f ≫ f ≫ f ≫ f ≫ f) = 𝟙 (F.obj X) := by
  rw [h, F.map_id]

theorem map_comp_pow_five {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X : C}
    (f : X ⟶ X) (h : f ≫ f ≫ f ≫ f ≫ f = 𝟙 X) :
    F.map f ≫ F.map f ≫ F.map f ≫ F.map f ≫ F.map f = 𝟙 (F.obj X) := by
  simp only [← F.map_comp, h, F.map_id]

theorem aPositiveSpace_pentagon :
    (aPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom) = 𝟙 _ :=
  map_pow_five (aPositiveSpace lattice).ψ stepHom stepHom_pow_five

theorem xPositiveSpace_pentagon :
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom) = 𝟙 _ :=
  map_pow_five (xPositiveSpace lattice).ψ stepHom stepHom_pow_five

theorem aPositiveSpace_map_stepHom_pow_five :
    (aPositiveSpace lattice).ψ.map stepHom ≫ (aPositiveSpace lattice).ψ.map stepHom ≫
      (aPositiveSpace lattice).ψ.map stepHom ≫ (aPositiveSpace lattice).ψ.map stepHom ≫
      (aPositiveSpace lattice).ψ.map stepHom = 𝟙 _ :=
  map_comp_pow_five (aPositiveSpace lattice).ψ stepHom stepHom_pow_five

theorem xPositiveSpace_map_stepHom_pow_five :
    (xPositiveSpace lattice).ψ.map stepHom ≫ (xPositiveSpace lattice).ψ.map stepHom ≫
      (xPositiveSpace lattice).ψ.map stepHom ≫ (xPositiveSpace lattice).ψ.map stepHom ≫
      (xPositiveSpace lattice).ψ.map stepHom = 𝟙 _ :=
  map_comp_pow_five (xPositiveSpace lattice).ψ stepHom stepHom_pow_five


theorem aPositiveSpace_map_stepHom_ne_id : (aPositiveSpace lattice).ψ.map stepHom ≠ 𝟙 _ := by
  intro h
  have hid : (RingHom.id (torusScheme ℚ lattice.aPositive.Λ).functionField).comp
      step.aPathIso.pullback.toRingHom = RingHom.id _ :=
    RingHom.ext fun z => congrArg (fun g => PositiveBirationalIso.pullback g z) h
  have hg := ClusterTransformation.toriMap_snd_pointOf (s := lattice) (RingHom.id _) step
  rw [hid] at hg
  obtain ⟨u, -, -, h1⟩ := step_aMap_spec _ _ hg
  have e : ∀ w, ((lattice.aPoint (RingHom.id _) w).toMul :
      (torusScheme ℚ lattice.aPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ lattice.aPositive.Λ) _ (AddMonoidAlgebra.single w 1) :=
    fun _ => rfl
  have h2 := congrArg Units.val h1
  rw [e, e] at h2
  have h3 := (AddMonoidAlgebra.single_left_inj one_ne_zero).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ lattice.aPositive.Λ) _ h2)
  exact absurd (lattice.quasidualBasis.injective h3) (by decide)

theorem xPositiveSpace_map_stepHom_ne_id : (xPositiveSpace lattice).ψ.map stepHom ≠ 𝟙 _ := by
  intro h
  have hid : (RingHom.id (torusScheme ℚ lattice.xPositive.Λ).functionField).comp
      step.xPathIso.pullback.toRingHom = RingHom.id _ :=
    RingHom.ext fun z => congrArg (fun g => PositiveBirationalIso.pullback g z) h
  have hg := ClusterTransformation.toriMap_fst_pointOf (s := lattice) (RingHom.id _) step
  rw [hid] at hg
  obtain ⟨v, -, h0, -⟩ := step_xMap_spec _ _ hg
  have h2 : (lattice.xPoint (RingHom.id _) (lattice.basis 0 + lattice.basis 1)).toMul =
      (lattice.xPoint (RingHom.id _) 0).toMul := by
    rw [map_add, toMul_add, h0, inv_mul_cancel, map_zero, toMul_zero]
  have e : ∀ w, ((lattice.xPoint (RingHom.id _) w).toMul :
      (torusScheme ℚ lattice.xPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _ (AddMonoidAlgebra.single w 1) :=
    fun _ => rfl
  have h3 := congrArg Units.val h2
  rw [e, e] at h3
  have h5 := congrFun ((AddMonoidAlgebra.single_left_inj one_ne_zero).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _ h3)) 0
  have hb : lattice.basis = Pi.basisFun ℤ (Fin 2) := rfl
  simp [hb] at h5

theorem stepHom_ne_id : stepHom ≠ 𝟙 base := fun h =>
  xPositiveSpace_map_stepHom_ne_id
    ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _))


theorem zero_not_frozen : (0 : Fin 2) ∉ lattice.frozen := fun h => h

def mirrorSwap : (lattice.mutate 0 zero_not_frozen).Iso lattice where
  σ := Equiv.swap 0 1
  frozen_iff _ := Iff.rfl
  d_eq a := by fin_cases a <;> rfl
  form_eq a b := by
    have hf : max ⌊(-1 : ℚ)⌋ 0 = 0 := by norm_num
    fin_cases a <;> fin_cases b <;> simp [mutate, form_basis, ε_one_zero, hf]

def mirrorStep : lattice.ClusterTransformation lattice :=
  (Quiver.Path.nil.cons
    (ClusterStep.mutate 0 zero_not_frozen : lattice ⟶ lattice.mutate 0 zero_not_frozen)).cons
    (ClusterStep.iso mirrorSwap : lattice.mutate 0 zero_not_frozen ⟶ lattice)

def mirrorPentagon : lattice.ClusterTransformation lattice :=
  (((mirrorStep.comp mirrorStep).comp mirrorStep).comp mirrorStep).comp mirrorStep

theorem mirrorStep_xMap_spec {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (mirrorStep.toriMap K).1 x = some y) : ∃ u : Kˣ,
      (u : K) = 1 + ((x (lattice.basis 0)).toMul : K) ∧
      (y (lattice.basis 0)).toMul = (x (lattice.basis 1)).toMul * u ∧
      (y (lattice.basis 1)).toMul = (x (lattice.basis 0)).toMul⁻¹ := by
  simp only [mirrorStep, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.xMap, Option.some.injEq] at h
  subst h
  refine ⟨h1.unit, h1.unit_spec, ?_, ?_⟩
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : mirrorSwap.σ.symm 0 = 1 := rfl
    rw [this, xMutation_basis, ε_one_zero]
    norm_num
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : mirrorSwap.σ.symm 1 = 0 := rfl
    rw [this, xMutation_basis]
    simp

theorem exchangeExponent_zero (j : Fin 2) :
    lattice.toSeed.exchangeExponent 0 (Seed.integral_row zero_not_frozen) j = if j = 1 then 1 else 0 := by
  have h := lattice.toSeed.exchangeExponent_cast 0 (Seed.integral_row zero_not_frozen) j
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
  · have : lattice.toSeed.ε 0 0 = 0 := by simp [LatticeSeed.toSeed, seed, Seed.toLatticeSeed]
    simp only [this] at h; simp only [if_neg (by decide : (0 : Fin 2) ≠ 1)]; exact_mod_cast h
  · simp only [ε_zero_one] at h; simp only [if_pos]; exact_mod_cast h

theorem mirrorStep_aMap_spec {K : Type} [CommRing K]
    (a b : lattice.quasidualLattice →+ Additive Kˣ)
    (h : (mirrorStep.toriMap K).2 a = some b) : ∃ u : Kˣ,
      (u : K) = ((a (lattice.quasidualBasis 1)).toMul : K) + 1 ∧
      (b (lattice.quasidualBasis 0)).toMul = (a (lattice.quasidualBasis 1)).toMul ∧
      (b (lattice.quasidualBasis 1)).toMul = (a (lattice.quasidualBasis 0)).toMul⁻¹ * u := by
  simp only [mirrorStep, ClusterTransformation.toriMap, Option.bind, ClusterStep.aMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.aMap, Option.some.injEq] at h
  subst h
  refine ⟨h1.unit, ?_, ?_, ?_⟩
  · rw [h1.unit_spec]
    simp [Seed.aPlus, Seed.aMinus, exchangeExponent_zero]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : mirrorSwap.σ.symm 0 = 1 := rfl
    rw [this, aMutation_basis]
    simp
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : mirrorSwap.σ.symm 1 = 0 := rfl
    rw [this, aMutation_basis]
    simp

theorem mirror_five {K : Type} [CommRing K] (x y u1 u2 u3 u4 u5 : Kˣ)
    (hu1 : (u1 : K) = 1 + x) (hu2 : (u2 : K) = 1 + ((y * u1 : Kˣ) : K))
    (hu3 : (u3 : K) = 1 + ((x⁻¹ * u2 : Kˣ) : K))
    (hu4 : (u4 : K) = 1 + (((y * u1)⁻¹ * u3 : Kˣ) : K))
    (hu5 : (u5 : K) = 1 + (((x⁻¹ * u2)⁻¹ * u4 : Kˣ) : K)) :
    ((y * u1)⁻¹ * u3)⁻¹ * u5 = x ∧ ((x⁻¹ * u2)⁻¹ * u4)⁻¹ = y := by
  simp only [mul_inv_rev, inv_inv, Units.val_mul] at hu2 hu3 hu4 hu5
  have ex : (x : K) * ↑x⁻¹ = 1 := Units.mul_inv x
  have ey : (y : K) * ↑y⁻¹ = 1 := Units.mul_inv y
  have e1 : (↑u1⁻¹ : K) * u1 = 1 := Units.inv_mul u1
  have e2 : (↑u2⁻¹ : K) * u2 = 1 := Units.inv_mul u2
  have hA : (x : K) * u3 = u1 * (1 + y) := by
    linear_combination x * hu3 + u2 * ex + hu2 - hu1
  have hB : x * u4 = y⁻¹ * u2 := Units.ext <| by
    simp only [Units.val_mul]
    linear_combination x * hu4 + ↑y⁻¹ * ↑u1⁻¹ * hA + ↑y⁻¹ * (1 + y) * e1 - ↑y⁻¹ * hu2 +
      (1 - u1) * ey - hu1
  have hB' : ((x : K) * u4) = ↑y⁻¹ * u2 := by rw [← Units.val_mul, hB, Units.val_mul]
  have hC : (y : K) * u5 = y + 1 := by
    linear_combination y * hu5 + y * ↑u2⁻¹ * hB' + y * ↑y⁻¹ * e2 + ey
  have key : y * u1 * u5 = x * u3 := Units.ext <| by
    simp only [Units.val_mul]
    linear_combination u1 * hC - hA
  have hB2 : u4 = x⁻¹ * (y⁻¹ * u2) := eq_inv_mul_of_mul_eq hB
  constructor
  · calc ((y * u1)⁻¹ * u3)⁻¹ * u5 = u3⁻¹ * (y * u1 * u5) := by group
      _ = u3⁻¹ * (x * u3) := by rw [key]
      _ = x := by rw [mul_comm x, inv_mul_cancel_left]
  · rw [hB2]; simp [mul_comm, mul_assoc, mul_left_comm]

theorem toriMap_fst_comp_mirrorStep {K : Type} [CommRing K]
    (c : lattice.ClusterTransformation lattice) :
    (ClusterTransformation.toriMap K (c.comp mirrorStep)).1 =
      fun x => ((c.toriMap K).1 x).bind (mirrorStep.toriMap K).1 := by
  funext x
  simp only [mirrorStep, Quiver.Path.comp_cons, Quiver.Path.comp_nil,
    ClusterTransformation.toriMap, Option.bind_assoc, Option.bind_some]

theorem toriMap_snd_comp_mirrorStep {K : Type} [CommRing K]
    (c : lattice.ClusterTransformation lattice) :
    (ClusterTransformation.toriMap K (c.comp mirrorStep)).2 =
      fun x => ((c.toriMap K).2 x).bind (mirrorStep.toriMap K).2 := by
  funext x
  simp only [mirrorStep, Quiver.Path.comp_cons, Quiver.Path.comp_nil,
    ClusterTransformation.toriMap, Option.bind_assoc, Option.bind_some]

theorem mirrorPentagon_isTrivial : mirrorPentagon.IsTrivial := by
  intro K _
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · rw [mirrorPentagon, toriMap_fst_comp_mirrorStep, toriMap_fst_comp_mirrorStep,
      toriMap_fst_comp_mirrorStep, toriMap_fst_comp_mirrorStep] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x4, ⟨x3, ⟨x2, ⟨x1, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨u1, hu1, h10, h11⟩ := mirrorStep_xMap_spec _ _ h1
    obtain ⟨u2, hu2, h20, h21⟩ := mirrorStep_xMap_spec _ _ h2
    obtain ⟨u3, hu3, h30, h31⟩ := mirrorStep_xMap_spec _ _ h3
    obtain ⟨u4, hu4, h40, h41⟩ := mirrorStep_xMap_spec _ _ h4
    obtain ⟨u5, hu5, h50, h51⟩ := mirrorStep_xMap_spec _ _ h5
    obtain ⟨k0, k1⟩ := mirror_five (x (lattice.basis 0)).toMul (x (lattice.basis 1)).toMul
      u1 u2 u3 u4 u5 hu1 (by rw [hu2, h10]) (by rw [hu3, h20, h11])
      (by rw [hu4, h30, h21, h10]) (by rw [hu5, h40, h31, h20, h11])
    refine xPoint_ext _ _ ?_ ?_
    · rw [h50, h41, h30, h21, h10]; exact k0
    · rw [h51, h40, h31, h20, h11]; exact k1
  · rw [mirrorPentagon, toriMap_snd_comp_mirrorStep, toriMap_snd_comp_mirrorStep,
      toriMap_snd_comp_mirrorStep, toriMap_snd_comp_mirrorStep] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x4, ⟨x3, ⟨x2, ⟨x1, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨u1, hu1, h10, h11⟩ := mirrorStep_aMap_spec _ _ h1
    obtain ⟨u2, hu2, h20, h21⟩ := mirrorStep_aMap_spec _ _ h2
    obtain ⟨u3, hu3, h30, h31⟩ := mirrorStep_aMap_spec _ _ h3
    obtain ⟨u4, hu4, h40, h41⟩ := mirrorStep_aMap_spec _ _ h4
    obtain ⟨u5, hu5, h50, h51⟩ := mirrorStep_aMap_spec _ _ h5
    obtain ⟨k0, k1⟩ := lyness_five (a (lattice.quasidualBasis 0)).toMul
      (a (lattice.quasidualBasis 1)).toMul u1 u2 u3 u4 u5 hu1 (by rw [hu2, h11])
      (by rw [hu3, h21, h10]) (by rw [hu4, h31, h20, h11]) (by rw [hu5, h41, h30, h21, h10])
    refine aPoint_ext _ _ ?_ ?_
    · rw [h50, h41, h30, h21, h10]; exact k0
    · rw [h51, h40, h31, h20, h11]; exact k1

def mirrorStepHom : base ⟶ base :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath mirrorStep)))

theorem mirrorStepHom_pow_five :
    mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom = 𝟙 base := by
  refine ObjectProperty.hom_ext _ ?_
  have h := (CategoryTheory.Quotient.sound _ (TrivialHomRel.of _ mirrorPentagon_isTrivial)).trans
    (CategoryTheory.Functor.map_id _ _)
  simp only [mirrorPentagon, Prefunctor.mapPath_comp, composePath_comp, Functor.map_comp,
    Category.assoc] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
  exact h

theorem aPositiveSpace_map_mirrorStepHom_pow_five :
    (aPositiveSpace lattice).ψ.map mirrorStepHom ≫ (aPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (aPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (aPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (aPositiveSpace lattice).ψ.map mirrorStepHom = 𝟙 _ :=
  map_comp_pow_five (aPositiveSpace lattice).ψ mirrorStepHom mirrorStepHom_pow_five

theorem xPositiveSpace_map_mirrorStepHom_pow_five :
    (xPositiveSpace lattice).ψ.map mirrorStepHom ≫ (xPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (xPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (xPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (xPositiveSpace lattice).ψ.map mirrorStepHom = 𝟙 _ :=
  map_comp_pow_five (xPositiveSpace lattice).ψ mirrorStepHom mirrorStepHom_pow_five

theorem xPositiveSpace_map_mirrorStepHom_ne_id :
    (xPositiveSpace lattice).ψ.map mirrorStepHom ≠ 𝟙 _ := by
  intro h
  have hid : (RingHom.id (torusScheme ℚ lattice.xPositive.Λ).functionField).comp
      mirrorStep.xPathIso.pullback.toRingHom = RingHom.id _ :=
    RingHom.ext fun z => congrArg (fun g => PositiveBirationalIso.pullback g z) h
  have hg := ClusterTransformation.toriMap_fst_pointOf (s := lattice) (RingHom.id _) mirrorStep
  rw [hid] at hg
  obtain ⟨v, -, -, h1⟩ := mirrorStep_xMap_spec _ _ hg
  have h2 : (lattice.xPoint (RingHom.id _) (lattice.basis 0 + lattice.basis 1)).toMul =
      (lattice.xPoint (RingHom.id _) 0).toMul := by
    rw [map_add, toMul_add, h1, mul_inv_cancel, map_zero, toMul_zero]
  have e : ∀ w, ((lattice.xPoint (RingHom.id _) w).toMul :
      (torusScheme ℚ lattice.xPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _ (AddMonoidAlgebra.single w 1) :=
    fun _ => rfl
  have h3 := congrArg Units.val h2
  rw [e, e] at h3
  have h5 := congrFun ((AddMonoidAlgebra.single_left_inj one_ne_zero).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _ h3)) 0
  have hb : lattice.basis = Pi.basisFun ℤ (Fin 2) := rfl
  simp [hb] at h5

theorem aPositiveSpace_map_mirrorStepHom_ne_id :
    (aPositiveSpace lattice).ψ.map mirrorStepHom ≠ 𝟙 _ := by
  intro h
  have hid : (RingHom.id (torusScheme ℚ lattice.aPositive.Λ).functionField).comp
      mirrorStep.aPathIso.pullback.toRingHom = RingHom.id _ :=
    RingHom.ext fun z => congrArg (fun g => PositiveBirationalIso.pullback g z) h
  have hg := ClusterTransformation.toriMap_snd_pointOf (s := lattice) (RingHom.id _) mirrorStep
  rw [hid] at hg
  obtain ⟨u, -, h0, -⟩ := mirrorStep_aMap_spec _ _ hg
  have e : ∀ w, ((lattice.aPoint (RingHom.id _) w).toMul :
      (torusScheme ℚ lattice.aPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ lattice.aPositive.Λ) _ (AddMonoidAlgebra.single w 1) :=
    fun _ => rfl
  have h2 := congrArg Units.val h0
  rw [e, e] at h2
  have h3 := (AddMonoidAlgebra.single_left_inj one_ne_zero).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ lattice.aPositive.Λ) _ h2)
  exact absurd (lattice.quasidualBasis.injective h3) (by decide)


def classOf (c : lattice.ClusterTransformation lattice) : base ⟶ base :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath c)))

theorem classOf_comp (c d : lattice.ClusterTransformation lattice) :
    classOf (c.comp d) = classOf c ≫ classOf d := by
  refine ObjectProperty.hom_ext _ ?_
  have h : (CategoryTheory.Quotient.functor TrivialHomRel).map
      (composePath ((Quiver.FreeGroupoid.of (LatticeSeed (Fin 2) (Fin 2 → ℤ))).mapPath
        (c.comp d))) =
      (CategoryTheory.Quotient.functor TrivialHomRel).map
        (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) ≫
      (CategoryTheory.Quotient.functor TrivialHomRel).map
        (composePath ((Quiver.FreeGroupoid.of _).mapPath d)) := by
    rw [Prefunctor.mapPath_comp, composePath_comp, Functor.map_comp]
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  exact h

theorem toriMap_generic_of_map_eq_id (c : lattice.ClusterTransformation lattice)
    (h : (xPositiveSpace lattice).ψ.map (classOf c) = 𝟙 _) :
    (c.toriMap (torusScheme ℚ lattice.xPositive.Λ).functionField).1
      (lattice.xPoint (RingHom.id _)) = some (lattice.xPoint (RingHom.id _)) := by
  have hid : (RingHom.id (torusScheme ℚ lattice.xPositive.Λ).functionField).comp
      c.xPathIso.pullback.toRingHom = RingHom.id _ :=
    RingHom.ext fun z => congrArg (fun g => PositiveBirationalIso.pullback g z) h
  have hg := ClusterTransformation.toriMap_fst_pointOf (s := lattice) (RingHom.id _) c
  rw [hid] at hg
  exact hg

theorem step_xMap_lyness {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (step.toriMap K).1 x = some y) :
    ((y (lattice.basis 0)).toMul : K) = ((x (lattice.basis 1)).toMul⁻¹ : Kˣ) ∧
    (((y (lattice.basis 1)).toMul⁻¹ : Kˣ) : K) * ((x (lattice.basis 0)).toMul : K) =
      ((x (lattice.basis 1)).toMul⁻¹ : Kˣ) + 1 := by
  obtain ⟨v, hv, h0, h1⟩ := step_xMap_spec x y h
  refine ⟨by rw [h0], ?_⟩
  rw [h1, Units.val_mul, mul_comm, ← mul_assoc, Units.mul_inv, one_mul, hv]

def latticeCoord (i : Fin 2) : (Fin 2 → ℤ) →+ ℤ :=
  (lattice.basis.coord i).toAddMonoidHom

def evalTwoThree : AddMonoidAlgebra ℚ lattice.xPositive.Λ →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ lattice.xPositive.Λ
    { toFun := fun v => (2 : ℚ) ^ (latticeCoord 0 (Multiplicative.toAdd v)) *
        (3 : ℚ) ^ (latticeCoord 1 (Multiplicative.toAdd v))
      map_one' := by
        have e (i : Fin 2) : latticeCoord i
            (Multiplicative.toAdd (1 : Multiplicative lattice.xPositive.Λ)) = 0 :=
          map_zero (latticeCoord i)
        simp only [e, zpow_zero, mul_one]
      map_mul' := fun v w => by
        have e (i : Fin 2) : latticeCoord i (Multiplicative.toAdd (v * w)) =
            latticeCoord i (Multiplicative.toAdd v) + latticeCoord i (Multiplicative.toAdd w) :=
          map_add (latticeCoord i) (Multiplicative.toAdd v) (Multiplicative.toAdd w)
        simp only [e, zpow_add₀ (two_ne_zero' ℚ), zpow_add₀ (three_ne_zero' ℚ)]
        ring }

theorem xPoint_id_apply (w : Fin 2 → ℤ) :
    ((lattice.xPoint (RingHom.id (torusScheme ℚ lattice.xPositive.Λ).functionField) w).toMul :
      (torusScheme ℚ lattice.xPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _
        (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ w 1) :=
  rfl

theorem xPoint_id_inv_apply (w : Fin 2 → ℤ) :
    ((((lattice.xPoint (RingHom.id (torusScheme ℚ lattice.xPositive.Λ).functionField)
      w).toMul)⁻¹ : ((torusScheme ℚ lattice.xPositive.Λ).functionField)ˣ) :
      (torusScheme ℚ lattice.xPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _
        (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (-w) 1) := by
  rw [← xPoint_id_apply, map_neg, toMul_neg]

theorem evalTwoThree_single (w : Fin 2 → ℤ) :
    evalTwoThree (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ w 1) =
      (2 : ℚ) ^ (latticeCoord 0 w) * (3 : ℚ) ^ (latticeCoord 1 w) := by
  unfold evalTwoThree
  erw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem latticeCoord_basis (i j : Fin 2) :
    latticeCoord i (lattice.basis j) = if j = i then 1 else 0 := by
  show lattice.basis.coord i (lattice.basis j) = _
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem latticeCoord_neg (i : Fin 2) (w : Fin 2 → ℤ) : latticeCoord i (-w) = -latticeCoord i w :=
  map_neg (latticeCoord i) w

theorem evalTwoThree_eq {p q : AddMonoidAlgebra ℚ lattice.xPositive.Λ}
    (h : algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ)
      (torusScheme ℚ lattice.xPositive.Λ).functionField p =
      algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _ q) :
    evalTwoThree p = evalTwoThree q :=
  congrArg evalTwoThree (IsFractionRing.injective (AddMonoidAlgebra ℚ lattice.xPositive.Λ)
    (torusScheme ℚ lattice.xPositive.Λ).functionField h)

theorem xPositiveSpace_map_stepHom_pow_two_ne_id :
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom) ≠ 𝟙 _ := by
  intro h
  have h' : (xPositiveSpace lattice).ψ.map (classOf (step.comp step)) = 𝟙 _ :=
    (congrArg (xPositiveSpace lattice).ψ.map (classOf_comp step step)).trans h
  have hg := toriMap_generic_of_map_eq_id _ h'
  rw [toriMap_fst_comp_step] at hg
  simp only [Option.bind_eq_some_iff] at hg
  obtain ⟨y1, h1, h2⟩ := hg
  obtain ⟨-, b1⟩ := step_xMap_lyness _ _ h1
  obtain ⟨a2, -⟩ := step_xMap_lyness _ _ h2
  have key := congrArg (fun t => t * ((lattice.xPoint (RingHom.id
    (torusScheme ℚ lattice.xPositive.Λ).functionField) (lattice.basis 0)).toMul :
      (torusScheme ℚ lattice.xPositive.Λ).functionField)) a2
  rw [b1, xPoint_id_apply, xPoint_id_inv_apply, ← map_mul, ← map_one (algebraMap
    (AddMonoidAlgebra ℚ lattice.xPositive.Λ) (torusScheme ℚ lattice.xPositive.Λ).functionField),
    ← map_add] at key
  have k := evalTwoThree_eq key
  simp only [map_mul, map_add, map_one, evalTwoThree_single, latticeCoord_neg,
    latticeCoord_basis] at k
  norm_num at k

theorem lyness_three {K : Type} [CommRing K] (A0 B0 A1 B1 B2 : K) (a1 : A1 = B0)
    (b1 : B1 * A0 = B0 + 1) (b2 : B2 * A1 = B1 + 1) (a3 : A0 = B2) :
    A0 * A0 * B0 = A0 + B0 + 1 := by
  linear_combination A0 * B0 * a3 - A0 * B2 * a1 + A0 * b2 + b1

theorem lyness_four {K : Type} [CommRing K] (A0 B0 A1 B1 A2 B2 B3 : K) (a1 : A1 = B0)
    (b1 : B1 * A0 = B0 + 1) (a2 : A2 = B1) (b2 : B2 * A1 = B1 + 1) (b3 : B3 * A2 = B2 + 1)
    (a4 : A0 = B3) : A0 * B0 * B0 = A0 + B0 + 1 := by
  linear_combination A0 * b2 - A0 * B0 * a1 + A0 * A1 * (B1 * a4 - B3 * a2 + b3 - b1) + b1

theorem xPositiveSpace_map_stepHom_pow_three_ne_id :
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom) ≠ 𝟙 _ := by
  intro h
  have hc : classOf ((step.comp step).comp step) = stepHom ≫ stepHom ≫ stepHom := by
    rw [classOf_comp, classOf_comp, Category.assoc]; rfl
  have hg := toriMap_generic_of_map_eq_id _
    ((congrArg (xPositiveSpace lattice).ψ.map hc).trans h)
  rw [toriMap_fst_comp_step, toriMap_fst_comp_step] at hg
  simp only [Option.bind_eq_some_iff] at hg
  obtain ⟨y2, ⟨y1, h1, h2⟩, h3⟩ := hg
  obtain ⟨a1, b1⟩ := step_xMap_lyness _ _ h1
  obtain ⟨-, b2⟩ := step_xMap_lyness _ _ h2
  obtain ⟨a3, -⟩ := step_xMap_lyness _ _ h3
  have key := lyness_three _ _ _ _ _ a1 b1 b2 a3
  rw [xPoint_id_apply, xPoint_id_inv_apply, ← map_mul, ← map_mul, ← map_one (algebraMap
    (AddMonoidAlgebra ℚ lattice.xPositive.Λ) (torusScheme ℚ lattice.xPositive.Λ).functionField),
    ← map_add, ← map_add] at key
  have k := evalTwoThree_eq key
  simp only [map_mul, map_add, map_one, evalTwoThree_single, latticeCoord_neg,
    latticeCoord_basis] at k
  norm_num at k

theorem xPositiveSpace_map_stepHom_pow_four_ne_id :
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom ≫ stepHom) ≠ 𝟙 _ := by
  intro h
  have hc : classOf (((step.comp step).comp step).comp step) =
      stepHom ≫ stepHom ≫ stepHom ≫ stepHom := by
    rw [classOf_comp, classOf_comp, classOf_comp, Category.assoc, Category.assoc]; rfl
  have hg := toriMap_generic_of_map_eq_id _
    ((congrArg (xPositiveSpace lattice).ψ.map hc).trans h)
  rw [toriMap_fst_comp_step, toriMap_fst_comp_step, toriMap_fst_comp_step] at hg
  simp only [Option.bind_eq_some_iff] at hg
  obtain ⟨y3, ⟨y2, ⟨y1, h1, h2⟩, h3⟩, h4⟩ := hg
  obtain ⟨a1, b1⟩ := step_xMap_lyness _ _ h1
  obtain ⟨a2, b2⟩ := step_xMap_lyness _ _ h2
  obtain ⟨-, b3⟩ := step_xMap_lyness _ _ h3
  obtain ⟨a4, -⟩ := step_xMap_lyness _ _ h4
  have key := lyness_four _ _ _ _ _ _ _ a1 b1 a2 b2 b3 a4
  rw [xPoint_id_apply, xPoint_id_inv_apply, ← map_mul, ← map_mul, ← map_one (algebraMap
    (AddMonoidAlgebra ℚ lattice.xPositive.Λ) (torusScheme ℚ lattice.xPositive.Λ).functionField),
    ← map_add, ← map_add] at key
  have k := evalTwoThree_eq key
  simp only [map_mul, map_add, map_one, evalTwoThree_single, latticeCoord_neg,
    latticeCoord_basis] at k
  norm_num at k

theorem stepHom_order_five :
    stepHom ≠ 𝟙 base ∧ stepHom ≫ stepHom ≠ 𝟙 base ∧ stepHom ≫ stepHom ≫ stepHom ≠ 𝟙 base ∧
      stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≠ 𝟙 base ∧
      stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom = 𝟙 base :=
  ⟨stepHom_ne_id,
    fun h => xPositiveSpace_map_stepHom_pow_two_ne_id
      ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _)),
    fun h => xPositiveSpace_map_stepHom_pow_three_ne_id
      ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _)),
    fun h => xPositiveSpace_map_stepHom_pow_four_ne_id
      ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _)),
    stepHom_pow_five⟩


theorem mirrorStep_xMap_rel {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (mirrorStep.toriMap K).1 x = some y) :
    ((y (lattice.basis 0)).toMul : K) =
      ((x (lattice.basis 1)).toMul : K) * (1 + ((x (lattice.basis 0)).toMul : K)) ∧
    ((y (lattice.basis 1)).toMul : K) * ((x (lattice.basis 0)).toMul : K) = 1 := by
  obtain ⟨u, hu, h0, h1⟩ := mirrorStep_xMap_spec x y h
  refine ⟨by rw [h0, Units.val_mul, hu], ?_⟩
  rw [h1, ← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem mirror_two {K : Type} [CommRing K] (A C A1 C1 : K) (a1 : A1 = C * (1 + A))
    (c1 : C1 * A = 1) (a2 : A = C1 * (1 + A1)) : A * A = 1 + C + C * A := by
  linear_combination A * a2 + (1 + A1) * c1 + a1

theorem mirror_three {K : Type} [CommRing K] (A C A1 C1 A2 : K) (a1 : A1 = C * (1 + A))
    (c1 : C1 * A = 1) (a2 : A2 = C1 * (1 + A1)) (c3 : C * A2 = 1) :
    A = C + C * C + C * C * A := by
  linear_combination (-A) * c3 + C * A * a2 + C * (1 + A1) * c1 + C * a1

theorem mirror_four {K : Type} [CommRing K] (A C A1 C1 A2 C2 A3 : K) (a1 : A1 = C * (1 + A))
    (c1 : C1 * A = 1) (a2 : A2 = C1 * (1 + A1)) (c2 : C2 * A1 = 1) (a3 : A3 = C2 * (1 + A2))
    (c4 : C * A3 = 1) : C * (1 + A) * A = C * (1 + A) * (C + 1) := by
  linear_combination C * A * a2 + C * (1 + A1) * c1 - A * A1 * c4 + A * C * A1 * a3 +
    A * C * (1 + A2) * c2 - (A - C) * a1

theorem xPositiveSpace_map_mirrorStepHom_pow_two_ne_id :
    (xPositiveSpace lattice).ψ.map (mirrorStepHom ≫ mirrorStepHom) ≠ 𝟙 _ := by
  intro h
  have hg := toriMap_generic_of_map_eq_id _
    ((congrArg (xPositiveSpace lattice).ψ.map (classOf_comp mirrorStep mirrorStep)).trans h)
  rw [toriMap_fst_comp_mirrorStep] at hg
  simp only [Option.bind_eq_some_iff] at hg
  obtain ⟨y1, h1, h2⟩ := hg
  obtain ⟨a1, c1⟩ := mirrorStep_xMap_rel _ _ h1
  obtain ⟨a2, -⟩ := mirrorStep_xMap_rel _ _ h2
  have key := mirror_two _ _ _ _ a1 c1 a2
  have key' : algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ)
      (torusScheme ℚ lattice.xPositive.Λ).functionField
      (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 0) 1 *
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 0) 1) =
      algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _
      (1 + @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 +
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 *
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 0) 1) := by
    simp only [map_mul, map_add, map_one]
    exact key
  have k := evalTwoThree_eq key'
  simp only [map_mul, map_add, map_one, evalTwoThree_single, latticeCoord_basis] at k
  norm_num at k

theorem xPositiveSpace_map_mirrorStepHom_pow_three_ne_id :
    (xPositiveSpace lattice).ψ.map (mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom) ≠ 𝟙 _ := by
  intro h
  have hc : classOf ((mirrorStep.comp mirrorStep).comp mirrorStep) =
      mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom := by
    rw [classOf_comp, classOf_comp, Category.assoc]; rfl
  have hg := toriMap_generic_of_map_eq_id _
    ((congrArg (xPositiveSpace lattice).ψ.map hc).trans h)
  rw [toriMap_fst_comp_mirrorStep, toriMap_fst_comp_mirrorStep] at hg
  simp only [Option.bind_eq_some_iff] at hg
  obtain ⟨y2, ⟨y1, h1, h2⟩, h3⟩ := hg
  obtain ⟨a1, c1⟩ := mirrorStep_xMap_rel _ _ h1
  obtain ⟨a2, -⟩ := mirrorStep_xMap_rel _ _ h2
  obtain ⟨-, c3⟩ := mirrorStep_xMap_rel _ _ h3
  have key := mirror_three _ _ _ _ _ a1 c1 a2 c3
  have key' : algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ)
      (torusScheme ℚ lattice.xPositive.Λ).functionField
      (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 0) 1) =
      algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _
      (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 +
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 *
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 +
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 *
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 *
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 0) 1) := by
    simp only [map_mul, map_add]
    exact key
  have k := evalTwoThree_eq key'
  simp only [map_mul, map_add, evalTwoThree_single, latticeCoord_basis] at k
  norm_num at k

theorem xPositiveSpace_map_mirrorStepHom_pow_four_ne_id :
    (xPositiveSpace lattice).ψ.map
      (mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom) ≠ 𝟙 _ := by
  intro h
  have hc : classOf (((mirrorStep.comp mirrorStep).comp mirrorStep).comp mirrorStep) =
      mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom := by
    rw [classOf_comp, classOf_comp, classOf_comp, Category.assoc, Category.assoc]; rfl
  have hg := toriMap_generic_of_map_eq_id _
    ((congrArg (xPositiveSpace lattice).ψ.map hc).trans h)
  rw [toriMap_fst_comp_mirrorStep, toriMap_fst_comp_mirrorStep,
    toriMap_fst_comp_mirrorStep] at hg
  simp only [Option.bind_eq_some_iff] at hg
  obtain ⟨y3, ⟨y2, ⟨y1, h1, h2⟩, h3⟩, h4⟩ := hg
  obtain ⟨a1, c1⟩ := mirrorStep_xMap_rel _ _ h1
  obtain ⟨a2, c2⟩ := mirrorStep_xMap_rel _ _ h2
  obtain ⟨a3, -⟩ := mirrorStep_xMap_rel _ _ h3
  obtain ⟨-, c4⟩ := mirrorStep_xMap_rel _ _ h4
  have key := mirror_four _ _ _ _ _ _ _ a1 c1 a2 c2 a3 c4
  have key' : algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ)
      (torusScheme ℚ lattice.xPositive.Λ).functionField
      (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 *
        (1 + @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 0) 1) *
        @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 0) 1) =
      algebraMap (AddMonoidAlgebra ℚ lattice.xPositive.Λ) _
      (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 *
        (1 + @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 0) 1) *
        (@AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ (lattice.basis 1) 1 + 1)) := by
    simp only [map_mul, map_add, map_one]
    exact key
  have k := evalTwoThree_eq key'
  simp only [map_mul, map_add, map_one, evalTwoThree_single, latticeCoord_basis] at k
  norm_num at k

theorem mirrorStepHom_order_five :
    mirrorStepHom ≠ 𝟙 base ∧ mirrorStepHom ≫ mirrorStepHom ≠ 𝟙 base ∧
      mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≠ 𝟙 base ∧
      mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≠ 𝟙 base ∧
      mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom = 𝟙 base :=
  ⟨fun h => xPositiveSpace_map_mirrorStepHom_ne_id
      ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _)),
    fun h => xPositiveSpace_map_mirrorStepHom_pow_two_ne_id
      ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _)),
    fun h => xPositiveSpace_map_mirrorStepHom_pow_three_ne_id
      ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _)),
    fun h => xPositiveSpace_map_mirrorStepHom_pow_four_ne_id
      ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _)),
    mirrorStepHom_pow_five⟩

end ClusterEnsemble.A2Pentagon

import Canon.Skein.Cluster.FockGoncharov.Scheme
import Canon.Lemmas.FockGoncharov.RankTwoSpace
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module ClusterEnsemble

/-- The Laurent polynomial ring `ℚ[ℤⁿ]`. -/
local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

/-- The coordinate `x_j`. -/
local notation "𝕩" j:max => AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)

namespace SchemeSanity

/-- `[v, w] = ∑_{a,b} v_a w_b ε_ab` for the lattice seed of a seed. -/
theorem bracket_toLatticeSeed {n : ℕ} (s : Seed (Fin n)) (v w : Fin n → ℤ) :
    s.toLatticeSeed.bracket v w = ∑ a, ∑ b, (v a : ℚ) * w b * s.ε a b := by
  have hc : (s.toLatticeSeed.basis.constr ℤ fun j => s.toLatticeSeed.d j • s.toLatticeSeed.basis j)
      w = fun j => w j * s.d j := by
    ext j
    simp [Seed.toLatticeSeed, Basis.constr_apply_fintype, Finset.sum_apply, Pi.single_apply,
      mul_comm]
  rw [LatticeSeed.bracket, LinearMap.compl₂_apply, hc]
  simp only [Seed.toLatticeSeed, LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hb : (s.d b : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos b).ne'
  push_cast
  field_simp

/-- The exchange matrix `[[0,1,-2],[-1,0,2],[1,-1,0]]`. -/
def ε3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, -2; -1, 0, 2; 1, -1, 0]

/-- The multipliers `(1, 1, 2)`. -/
def d3 : Fin 3 → ℤ := ![1, 1, 2]

/-- The seed `(Fin 3, ∅, ε3, d3)`; `ε̂ = ε d⁻¹` is skew with kernel `ℤ(1,1,1)`. -/
def seed3 : Seed (Fin 3) where
  frozen := ∅
  ε := ε3.map (Int.cast : ℤ → ℚ)
  ε_int i j _ := ⟨ε3 i j, rfl⟩
  d := d3
  d_pos i := by fin_cases i <;> simp [d3]
  gcd_d _ := Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
    (by simpa [d3] using Finset.gcd_dvd (s := Finset.univ) (f := d3) (Finset.mem_univ 0))
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [ε3, d3]

/-- Test (formula (33)): `(2, 2, 1)` lies in the right kernel of the rank-three seed, since
`∑_j ε_ij β_j = 0` for every `i`.
Catalogue: qt-def-right-kernel-of-the-form-on. -/
theorem mem_rightKernel_seed3 : (![2, 2, 1] : Fin 3 → ℤ) ∈ seed3.toLatticeSeed.rightKernel := by
  rw [LatticeSeed.rightKernel, LinearMap.mem_ker]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.flip_apply, bracket_toLatticeSeed, LinearMap.zero_apply]
  simp [Fin.sum_univ_three, seed3, ε3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val', Matrix.of_apply,
    Matrix.map_apply]

/-- Non-instance: `(1, 1, 1)` spans the LEFT kernel of the rank-three seed but is not in the right
kernel (`[e_1, (1,1,1)] = -1`).
Catalogue: qt-def-right-kernel-of-the-form-on. -/
theorem not_mem_rightKernel_seed3 : (![1, 1, 1] : Fin 3 → ℤ) ∉ seed3.toLatticeSeed.rightKernel := by
  intro h
  rw [LatticeSeed.rightKernel, LinearMap.mem_ker] at h
  have h0 := LinearMap.congr_fun h ![1, 0, 0]
  rw [LinearMap.flip_apply, bracket_toLatticeSeed, LinearMap.zero_apply] at h0
  simp [Fin.sum_univ_three, seed3, ε3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val', Matrix.of_apply,
    Matrix.map_apply] at h0
  norm_num at h0

/-- Test (formula (34)): `δ(2, 2, 1) ∈ K_A` for the rank-three seed.
Catalogue: qt-def-the-lattice-ka-i-ker-r. -/
theorem delta_mem_kernelLattice_seed3 :
    seed3.toLatticeSeed.delta ![2, 2, 1] ∈ seed3.toLatticeSeed.kernelLattice :=
  Submodule.mem_map_of_mem mem_rightKernel_seed3

/-- Non-instance: `δ(1, 1, 1) ∉ K_A` (it is `δ` of the left kernel).
Catalogue: qt-def-the-lattice-ka-i-ker-r. -/
theorem delta_not_mem_kernelLattice_seed3 :
    seed3.toLatticeSeed.delta ![1, 1, 1] ∉ seed3.toLatticeSeed.kernelLattice := by
  rw [LatticeSeed.kernelLattice, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact not_mem_rightKernel_seed3

/-- Degenerate case: for the zero form `K_A = Λ∨` (all of the cocharacters of `A_Λ`).
Catalogue: qt-def-the-lattice-ka-i-ker-r. -/
theorem kernelLattice_eq_top_of_form_eq_zero {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] (s : LatticeSeed I Λ) (h : s.form = 0) : s.kernelLattice = ⊤ := by
  refine eq_top_iff.2 fun x _ => ⟨s.delta.symm x, ?_, s.delta.apply_symm_apply x⟩
  show s.delta.symm x ∈ LinearMap.ker s.bracket.flip
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun v => ?_
  simp [LatticeSeed.bracket, h]

section HA

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)

/-- Test (formula (35)): `(t, a) ↦ χ_β(t) · a` on `𝔾_m × A_Λ` is `a_i ↦ t^{β(f_i)} a_i`, i.e. the
torus map of `v ↦ (β(v), v)`, `Λ° → ℤ × Λ°`.
Catalogue: qt-def-the-torus-ha-and-its-action-on-the-seed-a-torus. -/
theorem haAction_cocharacter (β : s.kernelLattice) :
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℤ
      ((Dual.eval ℤ s.kernelLattice β).toAddMonoidHom.prodMap
        (AddMonoidHom.id s.quasidualLattice)))) ≫ s.haAction =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℤ
      ((β : Dual ℤ s.quasidualLattice).toAddMonoidHom.prod
        (AddMonoidHom.id s.quasidualLattice)))) := by
  rw [LatticeSeed.haAction, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

/-- The pairing `⟨X_φ, χ_β⟩ = φ(β)`: the character `φ` of `H_A` after the cocharacter `χ_β` is
`t ↦ t^{φ(β)}`.
Catalogue: qt-def-the-torus-ha-and-its-action-on-the-seed-a-torus. -/
theorem haCocharacter_comp_character (β : s.kernelLattice) (φ : Dual ℤ s.kernelLattice) :
    s.haCocharacter β ≫ latticeTorus.character ℤ φ = torusScheme.powMap ℤ (φ β) := by
  have e : (Dual.eval ℤ s.kernelLattice β).toAddMonoidHom.comp (zmultiplesHom _ φ) =
      AddMonoidHom.mulLeft (φ β) := AddMonoidHom.ext_int (by simp)
  rw [LatticeSeed.haCocharacter, latticeTorus.cocharacter, latticeTorus.character, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← AddMonoidAlgebra.mapDomainRingHom_comp, e,
    torusScheme.powMap]

/-- Degenerate case: if the form has trivial right kernel, `H_A` is the trivial torus (every
character of `H_A` is trivial).
Catalogue: qt-def-the-torus-ha-and-its-action-on-the-seed-a-torus. -/
theorem haTorus_character_eq_zero (h : s.rightKernel = ⊥) (φ : Dual ℤ s.kernelLattice) :
    (latticeTorus.character ℤ φ : s.haTorus ⟶ torusScheme ℤ ℤ) =
      latticeTorus.character ℤ 0 := by
  have : Subsingleton s.kernelLattice := by
    rw [LatticeSeed.kernelLattice, h, Submodule.map_bot]; infer_instance
  have hφ : φ = 0 := LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  rw [hφ]

end HA

/-- `pr₁ ∘ π = p`.
Catalogue: qt-con-the-map-a-x-a. -/
theorem graphMap_fst {A X : Scheme} (p : A ⟶ X) : graphMap p ≫ prod.fst = p := by
  simp only [graphMap, diag, prod.lift_map, Category.comp_id]
  exact prod.lift_fst _ _

/-- `pr₂ ∘ π = Id_A`.
Catalogue: qt-con-the-map-a-x-a. -/
theorem graphMap_snd {A X : Scheme} (p : A ⟶ X) : graphMap p ≫ prod.snd = 𝟙 A := by
  simp only [graphMap, diag, prod.lift_map, Category.comp_id]
  exact prod.lift_snd _ _

/-- The morphism `θ(G, H₁) → θ(G, H₂)` of tautological spaces with every component `f`. -/
def tautHom {G : Type} [Groupoid.{0} G] [IsConnected G] {H₁ H₂ : PositiveTorus} (f : H₁ ⟶ H₂) :
    (PositiveSpace.tautological G H₁).Hom (PositiveSpace.tautological G H₂) where
  μ := 𝟭 G
  m := { app := fun _ => f, naturality := fun _ _ _ => PositiveMap.ext rfl }

/-- Every positive map `f : H₁ ⇢ H₂` gives a morphism `θ(G, H₁) → θ(G, H₂)` with components `f`
(the components go from `ψ_X` to `ψ_Y ∘ μ`).
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
theorem exists_hom_tautological (G : Type) [Groupoid.{0} G] [IsConnected G] {H₁ H₂ : PositiveTorus}
    (f : H₁ ⟶ H₂) : ∃ F : (PositiveSpace.tautological G H₁).Hom (PositiveSpace.tautological G H₂),
      F.μ = 𝟭 G ∧ ∀ α, F.m.app α = f :=
  ⟨{ μ := 𝟭 G, m := { app := fun _ => f, naturality := fun _ _ _ => PositiveMap.ext rfl } }, rfl,
    fun _ => rfl⟩

/-- A monomial isomorphism `X^v ↦ X^{e(v)}` gives a strict morphism.
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
theorem isStrict_monomialIso (G : Type) [Groupoid.{0} G] [IsConnected G] {H₁ H₂ : PositiveTorus}
    (e : H₂.Λ ≃+ H₁.Λ) : (tautHom (G := G) (PositiveTorus.Birational.toPos.map
      (show @Quiver.Hom PositiveTorus.Birational _ H₁ H₂ from
        PositiveTorus.monomialIso e))).IsStrict := by
  intro α
  refine ⟨e.toAddMonoidHom, fun v => Subtype.ext ?_⟩
  exact (latticeTorus.monomialPullback_algebraMap e (AddMonoidAlgebra.single v 1)).trans
    (congrArg _ (AddMonoidAlgebra.domCongr_single _ _ _))

/-- A monomial `X^w` does not vanish at `x = -1, y = 1`. -/
theorem evalNegOne_single_ne_zero (w : Fin 2 →₀ ℤ) :
    RankTwo.evalNegOne (AddMonoidAlgebra.single w 1 : 𝕃 2) ≠ 0 := by
  intro h
  have hu : (AddMonoidAlgebra.single w 1 : 𝕃 2) * AddMonoidAlgebra.single (-w) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, ← AddMonoidAlgebra.one_def]
  have := congrArg RankTwo.evalNegOne hu
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

/-- Non-instance: `x ↦ x, y ↦ y(1 + x)` is a positive birational isomorphism but not a torus
homomorphism (`y(1 + x)` is not a character: it vanishes at `x = -1, y = 1`).
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
theorem not_isStrict_rankTwo :
    ¬ (tautHom (G := Chaotic Unit)
      (PositiveTorus.Birational.toPos.map (RankTwo.chartMap true))).IsStrict := by
  intro h
  obtain ⟨φ, hφ⟩ := h (Chaotic.of ())
  have h1 : RankTwo.rankTwoPullback (algebraMap (𝕃 2) RankTwo.K2 (𝕩 (1 : Fin 2))) =
      algebraMap (𝕃 2) RankTwo.K2 (AddMonoidAlgebra.single (φ (Finsupp.single 1 1)) 1 : 𝕃 2) :=
    congrArg Subtype.val (hφ (Finsupp.single 1 1))
  rw [RankTwo.rankTwoPullback_x1, ← map_one (algebraMap (𝕃 2) RankTwo.K2), ← map_add,
    ← map_mul] at h1
  have h2 : 𝕩 (1 : Fin 2) * RankTwo.u2 =
      (AddMonoidAlgebra.single (φ (Finsupp.single 1 1)) 1 : 𝕃 2) :=
    IsFractionRing.injective _ _ h1
  have h3 := congrArg RankTwo.evalNegOne h2
  rw [map_mul, RankTwo.evalNegOne_u2, mul_zero] at h3
  exact evalNegOne_single_ne_zero _ h3.symm

/-- Equal open immersions have equal pullbacks on function fields. -/
theorem functionFieldPullback_congr {Z Y : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace Y]
    (f g : Z ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    f.functionFieldPullback = g.functionFieldPullback := by
  subst h; rfl

/-- The whole space of an irreducible scheme is a non-empty open. -/
instance nonempty_top {X : Scheme.{0}} [IrreducibleSpace X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, Set.mem_univ _⟩⟩

/-- The pullback of the identity on function fields is the identity. -/
theorem functionFieldPullback_id {Y : Scheme.{0}} [IrreducibleSpace Y] (F : Y.functionField) :
    (Scheme.Hom.functionFieldPullback (𝟙 Y)).hom F = F := by
  simp only [Scheme.Hom.functionFieldPullback, Scheme.Hom.stalkMap_id]
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl]

/-- The germ at the generic point of a global section of an open immersion's source is the pullback
of the germ of the section it comes from. -/
theorem appTop_germ {Z Y : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace Y] (f : Z ⟶ Y)
    [IsOpenImmersion f] (x : Γ(Y, ⊤)) :
    Z.germToFunctionField ⊤ (f.appTop x) =
      f.functionFieldPullback.hom (Y.germToFunctionField ⊤ x) := by
  have h := f.germ_stalkMap ⊤ (genericPoint Z) (Set.mem_univ _)
  have h' := congrArg (fun k => k.hom x) h
  simp only [CommRingCat.comp_apply] at h'
  change Z.presheaf.germ (f ⁻¹ᵁ ⊤) _ _ (f.app ⊤ x) = _
  rw [← h', Scheme.Hom.functionFieldPullback, CommRingCat.comp_apply]
  congr 1
  simp only [TopCat.Presheaf.stalkCongr, Scheme.germToFunctionField]
  exact congrArg (fun k => k.hom x) (Y.presheaf.germ_stalkSpecializes (U := ⊤) (Set.mem_univ _)
    (specializes_of_eq (genericPoint_eq_of_isOpenImmersion f))).symm

/-- Two morphisms from an integral scheme to an affine scheme agreeing on global sections after the
germ at the generic point are equal. -/
theorem ext_of_germ {Z : Scheme.{0}} [IsIntegral Z] {R : CommRingCat.{0}} (a b : Z ⟶ Spec R)
    (h : ∀ x, Z.germToFunctionField ⊤ (a.appTop x) = Z.germToFunctionField ⊤ (b.appTop x)) :
    a = b := by
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  exact Z.germToFunctionField_injective ⊤ (h x)

/-- Open immersions from an integral scheme to an irreducible affine scheme with equal pullbacks on
function fields are equal. -/
theorem eq_of_functionFieldPullback {Z : Scheme.{0}} [IsIntegral Z] {R : CommRingCat.{0}}
    [IrreducibleSpace (Spec R)] (a b : Z ⟶ Spec R) [IsOpenImmersion a] [IsOpenImmersion b]
    (h : ∀ F, a.functionFieldPullback.hom F = b.functionFieldPullback.hom F) : a = b :=
  ext_of_germ a b fun x => by rw [appTop_germ, appTop_germ, h]

/-- A flat morphism of irreducible schemes sends the generic point to the generic point. -/
theorem genericPoint_eq_of_flat {Z Y : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace Y]
    (f : Z ⟶ Y) [Flat f] : f (genericPoint Z) = genericPoint Y := by
  obtain ⟨x, hx, hfx⟩ := Flat.generalizingMap f (genericPoint_specializes (f (genericPoint Z)))
  rw [← hfx, (hx.antisymm (genericPoint_specializes x)).eq]

/-- For an open immersion the pullback on function fields as a flat morphism is the pullback as
an open immersion. -/
theorem flatFunctionFieldPullback_eq {Z Y : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace Y]
    (f : Z ⟶ Y) [IsOpenImmersion f] : f.flatFunctionFieldPullback = f.functionFieldPullback :=
  rfl

/-- Equal flat morphisms have equal pullbacks on function fields. -/
theorem flatFunctionFieldPullback_congr {Z Y : Scheme.{0}} [IrreducibleSpace Z]
    [IrreducibleSpace Y] (f g : Z ⟶ Y) [Flat f] [Flat g] (h : f = g) :
    f.flatFunctionFieldPullback = g.flatFunctionFieldPullback := by
  subst h; rfl

/-- The flat pullback of the identity on function fields is the identity. -/
theorem flatFunctionFieldPullback_id {Y : Scheme.{0}} [IrreducibleSpace Y] (F : Y.functionField) :
    (Scheme.Hom.flatFunctionFieldPullback (𝟙 Y)).hom F = F :=
  functionFieldPullback_id F

/-- The germ at the generic point of a global section of a flat morphism's source is the pullback
of the germ of the section it comes from. -/
theorem appTop_germ_flat {Z Y : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace Y]
    (f : Z ⟶ Y) [Flat f] (x : Γ(Y, ⊤)) :
    Z.germToFunctionField ⊤ (f.appTop x) =
      f.flatFunctionFieldPullback.hom (Y.germToFunctionField ⊤ x) := by
  have h := f.germ_stalkMap ⊤ (genericPoint Z) (Set.mem_univ _)
  have h' := congrArg (fun k => k.hom x) h
  simp only [CommRingCat.comp_apply] at h'
  change Z.presheaf.germ (f ⁻¹ᵁ ⊤) _ _ (f.app ⊤ x) = _
  rw [← h', Scheme.Hom.flatFunctionFieldPullback, CommRingCat.comp_apply]
  congr 1
  simp only [TopCat.Presheaf.stalkCongr, Scheme.germToFunctionField]
  exact congrArg (fun k => k.hom x) (Y.presheaf.germ_stalkSpecializes (U := ⊤) (Set.mem_univ _)
    (specializes_of_eq (genericPoint_eq_of_flat f))).symm

/-- Flat morphisms from an integral scheme to an irreducible affine scheme with equal pullbacks on
function fields are equal. -/
theorem eq_of_flatFunctionFieldPullback {Z : Scheme.{0}} [IsIntegral Z] {R : CommRingCat.{0}}
    [IrreducibleSpace (Spec R)] (a b : Z ⟶ Spec R) [Flat a] [Flat b]
    (h : ∀ F, a.flatFunctionFieldPullback.hom F = b.flatFunctionFieldPullback.hom F) : a = b :=
  ext_of_germ a b fun x => by rw [appTop_germ_flat, appTop_germ_flat, h]

/-- `ℤ[Λ] → ℚ(Λ)` read through `K(Spec ℤ[Λ]) ≃ ℚ(Λ)` is `ℤ[Λ] ⊆ ℚ[Λ] → ℚ(Λ)`: the comparison of
function fields is the identity on Laurent polynomials with integer coefficients.
Catalogue: qt-con-construction-of-the-scheme-x-by-gluing-coordinate-tori. -/
theorem functionFieldEquiv_algebraMap {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    (r : AddMonoidAlgebra ℤ Λ) :
    latticeTorus.functionFieldEquiv Λ
        (algebraMap (AddMonoidAlgebra ℤ Λ) (torusScheme ℤ Λ).functionField r) =
      algebraMap (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField
        (AddMonoidAlgebra.mapRingHom Λ (Int.castRingHom ℚ) r) := by
  let _ : Algebra (AddMonoidAlgebra ℤ Λ) (torusScheme ℚ Λ).functionField :=
    ((algebraMap (AddMonoidAlgebra ℚ Λ) _).comp
      (AddMonoidAlgebra.mapRingHom Λ (Int.castRingHom ℚ))).toAlgebra
  unfold latticeTorus.functionFieldEquiv
  exact AlgEquiv.commutes _ r

/-- Two charts `(α, f)`, `(α, g)` of `X*` over the same coordinate torus coincide only if the loop
transition `ψ_{g ≫ f⁻¹}` is the identity (charts are compared through the transitions).
Catalogue: qt-con-construction-of-the-scheme-x-by-gluing-coordinate-tori. -/
theorem pullback_eq_of_chart_eq {X : PositiveSpace.{0}} {α₀ : X.G} (Y : X.GluedScheme α₀)
    {α : X.G} (f g : α ⟶ α₀) (h : Y.chart ⟨α, f⟩ = Y.chart ⟨α, g⟩)
    (F : (torusScheme ℚ (X.ψ.obj α).Λ).functionField) :
    (X.ψ.map (g ≫ Groupoid.inv f)).pullback F = F := by
  have hκ := functionFieldPullback_congr _ _ h
  have : IsIso (Y.chart ⟨α, g⟩).functionFieldPullback := by
    unfold Scheme.Hom.functionFieldPullback; infer_instance
  obtain ⟨G, rfl⟩ := ((asIso (Y.chart ⟨α, g⟩).functionFieldPullback).commRingCatIsoToRingEquiv.trans
    (latticeTorus.functionFieldEquiv _)).surjective F
  have h1 := Y.pullback_chart ⟨α, f⟩ ⟨α, g⟩ G
  rw [hκ] at h1
  exact h1.symm

/-- Conversely, charts `(α, f)`, `(α, g)` whose loop transition is the identity are identified in
`X*` (maximality of the gluing; for a tautological space all charts coincide, `X* = H`).
Catalogue: qt-con-construction-of-the-scheme-x-by-gluing-coordinate-tori. -/
theorem chart_eq_of_pullback_eq {X : PositiveSpace.{0}} {α₀ : X.G} (Y : X.GluedScheme α₀)
    {α : X.G} (f g : α ⟶ α₀) (hψ : ∀ F, (X.ψ.map (g ≫ Groupoid.inv f)).pullback F = F) :
    Y.chart ⟨α, f⟩ = Y.chart ⟨α, g⟩ := by
  have : Nonempty (⊤ : (torusScheme ℤ (X.ψ.obj α).Λ).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have h := Y.maximal ⟨α, f⟩ ⟨α, g⟩ ⊤ (⊤ : (torusScheme ℤ (X.ψ.obj α).Λ).Opens).ι
    fun F => by rw [hψ, RingEquiv.symm_apply_apply]
  rw [← Scheme.topIso_hom] at h
  exact ((cancel_epi _).1 h).symm

/-- The embeddings of `X**` are jointly monic on compatible families (uniqueness in the universal
property).
Catalogue: qt-def-the-scheme-x-and-its-universal-property. -/
theorem coreScheme_ext {X : PositiveSpace.{0}} {α₀ : X.G} (Y : X.CoreScheme α₀) {Z : Scheme.{0}}
    [IsIntegral Z] (u v : Z ⟶ Y.toScheme) [∀ c, Flat (u ≫ Y.embed c)] [∀ c, Mono (u ≫ Y.embed c)]
    (hc : X.IsCompatibleEmbedding fun c => u ≫ Y.embed c) (h : ∀ c, u ≫ Y.embed c = v ≫ Y.embed c) :
    u = v :=
  (Y.universal Z _ hc).unique (fun _ => rfl) fun c => (h c).symm

/-- Two embeddings `(α, f)`, `(α, g)` of `X**` into the same torus coincide only if the loop
transition `ψ_{g ≫ f⁻¹}` is the identity (compatibility with the transitions).
Catalogue: qt-def-the-scheme-x-and-its-universal-property. -/
theorem pullback_eq_of_embed_eq {X : PositiveSpace.{0}} {α₀ : X.G} (Y : X.CoreScheme α₀)
    {α : X.G} (f g : α ⟶ α₀) (h : Y.embed ⟨α, f⟩ = Y.embed ⟨α, g⟩)
    (F : (torusScheme ℚ (X.ψ.obj α).Λ).functionField) :
    (X.ψ.map (g ≫ Groupoid.inv f)).pullback F = F := by
  have hκ := flatFunctionFieldPullback_congr _ _ h
  have h1 := Y.isCompatible ⟨α, f⟩ ⟨α, g⟩ ((latticeTorus.functionFieldEquiv _).symm F)
  rw [hκ, RingEquiv.apply_symm_apply] at h1
  exact ((latticeTorus.functionFieldEquiv _).symm.injective
    ((Y.embed ⟨α, g⟩).flatFunctionFieldPullback.hom.injective h1)).symm

/-- The embeddings of `X**` (flat monomorphisms) are open immersions exactly when they are locally
of finite presentation: on finitely presented embeddings the class is the source's open embeddings.
Catalogue: qt-def-the-scheme-x-and-its-universal-property. -/
theorem isOpenImmersion_embed_iff {X : PositiveSpace.{0}} {α₀ : X.G} (Y : X.CoreScheme α₀)
    (c : Σ α : X.G, α ⟶ α₀) :
    IsOpenImmersion (Y.embed c) ↔ LocallyOfFinitePresentation (Y.embed c) :=
  ⟨fun _ => inferInstance, fun _ => IsOpenImmersion.of_flat_of_mono _⟩

/-- `H` with every embedding `𝟙`, the scheme `X**` of a tautological space `θ(G, H)`. -/
def tautCoreScheme (G : Type) [Groupoid.{0} G] [IsConnected G] (H : PositiveTorus) (α₀ : G) :
    (PositiveSpace.tautological G H).CoreScheme α₀ where
  toScheme := torusScheme ℤ H.Λ
  embed _ := 𝟙 (torusScheme ℤ H.Λ)
  flat _ := inferInstanceAs (Flat (𝟙 (torusScheme ℤ H.Λ)))
  mono _ := inferInstanceAs (Mono (𝟙 (torusScheme ℤ H.Λ)))
  isCompatible c d F :=
    (flatFunctionFieldPullback_id (Y := torusScheme ℤ H.Λ) F).trans
      (((latticeTorus.functionFieldEquiv H.Λ).symm_apply_apply F).symm.trans
        (flatFunctionFieldPullback_id (Y := torusScheme ℤ H.Λ) _).symm)
  universal Z _ j hi _ hj := by
    refine ⟨j ⟨α₀, 𝟙 α₀⟩, fun c => ?_, fun u hu => ?_⟩
    · refine (Category.comp_id _).trans
        (@eq_of_flatFunctionFieldPullback Z _ (.of (AddMonoidAlgebra ℤ H.Λ)) _ (j ⟨α₀, 𝟙 α₀⟩)
          (j c) (hi _) (hi c) fun F => ?_)
      refine (hj ⟨α₀, 𝟙 α₀⟩ c F).trans ?_
      exact congrArg (j c).flatFunctionFieldPullback.hom
        ((latticeTorus.functionFieldEquiv H.Λ).symm_apply_apply F)
    · exact (Category.comp_id u).symm.trans (hu ⟨α₀, 𝟙 α₀⟩)

/-- Degenerate case: for a tautological space `θ(G, H)` (every transition the identity), `H` with
every embedding `𝟙` is `X**`.
Catalogue: qt-def-the-scheme-x-and-its-universal-property. -/
theorem exists_coreScheme_tautological (G : Type) [Groupoid.{0} G] [IsConnected G]
    (H : PositiveTorus) (α₀ : G) :
    ∃ Y : (PositiveSpace.tautological G H).CoreScheme α₀,
      ∃ e : Y.toScheme ≅ torusScheme ℤ H.Λ, ∀ c, Y.embed c = e.hom :=
  ⟨tautCoreScheme G H α₀, Iso.refl _, fun _ => rfl⟩

/-- Non-instance: on `𝔾_m²` with two charts glued by `x ↦ x, y ↦ y(1 + x)`, the identity
embeddings of `𝔾_m² = Spec ℤ[x^±, y^±]` into both charts are not compatible (`y ≠ y(1 + x)`).
Catalogue: qt-def-the-scheme-x-and-its-universal-property. -/
theorem not_isCompatibleEmbedding_id_rankTwo :
    ¬ @PositiveSpace.IsCompatibleEmbedding RankTwo.rankTwoSpace (Chaotic.of false)
      (torusScheme ℤ (Fin 2 →₀ ℤ)) _ (fun _ => 𝟙 (torusScheme ℤ (Fin 2 →₀ ℤ)))
      (fun _ => inferInstanceAs (Flat (𝟙 (torusScheme ℤ (Fin 2 →₀ ℤ)))))
      (fun _ => inferInstanceAs (Mono (𝟙 (torusScheme ℤ (Fin 2 →₀ ℤ))))) := by
  intro h
  let y : AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ) := AddMonoidAlgebra.single (Finsupp.single 1 1) 1
  have h1 := h ⟨Chaotic.of false, Chaotic.hom _ _⟩ ⟨Chaotic.of true, Chaotic.hom _ _⟩
    (algebraMap (AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)) (torusScheme ℤ (Fin 2 →₀ ℤ)).functionField y)
  let e := latticeTorus.functionFieldEquiv (Fin 2 →₀ ℤ)
  have h1' : algebraMap _ (torusScheme ℤ (Fin 2 →₀ ℤ)).functionField y =
      e.symm (RankTwo.rankTwoPullback (e (algebraMap _ _ y))) :=
    (flatFunctionFieldPullback_id _).symm.trans
      (h1.trans (flatFunctionFieldPullback_id (Y := torusScheme ℤ (Fin 2 →₀ ℤ)) _))
  have h2 := congrArg e h1'
  rw [RingEquiv.apply_symm_apply, functionFieldEquiv_algebraMap] at h2
  have hy : AddMonoidAlgebra.mapRingHom (Fin 2 →₀ ℤ) (Int.castRingHom ℚ) y = 𝕩 (1 : Fin 2) := by
    rw [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
    exact congrArg _ Int.cast_one
  rw [hy] at h2
  change algebraMap (𝕃 2) RankTwo.K2 (𝕩 (1 : Fin 2)) =
    RankTwo.rankTwoPullback (algebraMap (𝕃 2) RankTwo.K2 (𝕩 (1 : Fin 2))) at h2
  rw [RankTwo.rankTwoPullback_x1, ← map_one (algebraMap (𝕃 2) RankTwo.K2), ← map_add,
    ← map_mul] at h2
  have h3 := congrArg RankTwo.evalNegOne (IsFractionRing.injective _ _ h2)
  rw [map_mul, show (1 + 𝕩 (0 : Fin 2) : 𝕃 2) = RankTwo.u2 from rfl, RankTwo.evalNegOne_u2,
    mul_zero] at h3
  exact evalNegOne_single_ne_zero _ h3

/-- A good Laurent polynomial (integer coefficients) is universally Laurent over `ℚ`.
Catalogue: qt-def-universally-laurent-polynomial-on-a-positive-space. -/
theorem goodLaurent_le_universallyLaurent (X : PositiveSpace.{0}) (α : X.G) :
    X.goodLaurent α ≤ X.universallyLaurent α := by
  intro F hF
  simp only [PositiveSpace.goodLaurent, PositiveSpace.universallyLaurent, Subring.mem_iInf,
    Subring.mem_comap] at hF ⊢
  intro β f
  obtain ⟨a, ha⟩ := hF β f
  exact ⟨_, ha⟩

/-- Non-instance: the constant `1/2` is a Laurent polynomial over `ℚ` but never a good Laurent
polynomial (coefficients are integers).
Catalogue: qt-def-universally-laurent-polynomial-on-a-positive-space. -/
theorem half_not_mem_goodLaurent (X : PositiveSpace.{0}) (α : X.G) :
    algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ) (torusScheme ℚ (X.ψ.obj α).Λ).functionField
      (AddMonoidAlgebra.single 0 (1 / 2)) ∉ X.goodLaurent α := by
  intro h
  simp only [PositiveSpace.goodLaurent, Subring.mem_iInf, Subring.mem_comap] at h
  have h1 := h α (𝟙 α)
  rw [X.ψ.map_id] at h1
  obtain ⟨a, ha⟩ := h1
  have ha' : algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ)
      (torusScheme ℚ (X.ψ.obj α).Λ).functionField
      (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) a) =
      algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ) (torusScheme ℚ (X.ψ.obj α).Λ).functionField
        (AddMonoidAlgebra.single 0 (1 / 2)) := ha
  have h2 := congrArg (fun b : AddMonoidAlgebra ℚ (X.ψ.obj α).Λ => b.coeff 0)
    (IsFractionRing.injective (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ)
      (torusScheme ℚ (X.ψ.obj α).Λ).functionField ha')
  simp [AddMonoidAlgebra.coeff_single] at h2
  have h3 : ((2 * a.coeff 0 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h3
  omega

/-- Non-instance: `y⁻¹ ∈ ℤ[H]` in the chart `false` of `𝔾_m²` glued by `y ↦ y(1 + x)` is not good:
its pullback `y⁻¹(1 + x)⁻¹` is not a Laurent polynomial.
Catalogue: qt-def-universally-laurent-polynomial-on-a-positive-space. -/
theorem yInv_not_mem_goodLaurent :
    algebraMap (𝕃 2) RankTwo.K2 (AddMonoidAlgebra.single (-Finsupp.single 1 1) 1) ∉
      RankTwo.rankTwoSpace.goodLaurent (Chaotic.of false) := by
  intro hm
  let yInv : 𝕃 2 := AddMonoidAlgebra.single (-Finsupp.single 1 1) 1
  have hy : yInv * 𝕩 (1 : Fin 2) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, ← AddMonoidAlgebra.one_def]
  obtain ⟨a, ha⟩ := Subring.mem_comap.mp (Subring.mem_iInf.mp (Subring.mem_iInf.mp
    (goodLaurent_le_universallyLaurent _ _ hm) (Chaotic.of true))
    (Chaotic.hom (Chaotic.of true) (Chaotic.of false)))
  let a' : 𝕃 2 := a
  change algebraMap (𝕃 2) RankTwo.K2 a' = RankTwo.rankTwoPullback (algebraMap _ _ yInv) at ha
  have e : algebraMap (𝕃 2) RankTwo.K2 (a' * (𝕩 (1 : Fin 2) * RankTwo.u2)) =
      algebraMap (𝕃 2) RankTwo.K2 1 := by
    have hx1 : RankTwo.rankTwoPullback (algebraMap _ _ (𝕩 (1 : Fin 2))) =
        algebraMap (𝕃 2) RankTwo.K2 (𝕩 (1 : Fin 2)) * algebraMap _ _ RankTwo.u2 := by
      rw [RankTwo.rankTwoPullback_x1, RankTwo.u2, map_add, map_one]
    rw [map_mul, map_mul, ha, ← hx1, ← map_mul RankTwo.rankTwoPullback,
      ← map_mul (algebraMap (𝕃 2) RankTwo.K2), hy, map_one, map_one]
  have e' := congrArg RankTwo.evalNegOne (IsFractionRing.injective _ _ e)
  rw [map_mul, map_mul, RankTwo.evalNegOne_u2, mul_zero, mul_zero, map_one] at e'
  exact zero_ne_one e'

/-- Admission across a non-trivial transition: `x ∈ ℤ[H]` in the chart `false` of `𝔾_m²` glued by
`x ↦ x, y ↦ y(1 + x)` is a good Laurent polynomial (the transition fixes `x`).
Catalogue: qt-def-universally-laurent-polynomial-on-a-positive-space. -/
theorem x_mem_goodLaurent_rankTwo :
    algebraMap (𝕃 2) RankTwo.K2 (AddMonoidAlgebra.single (Finsupp.single 0 1) 1) ∈
      RankTwo.rankTwoSpace.goodLaurent (Chaotic.of false) := by
  refine Subring.mem_iInf.mpr fun β => Subring.mem_iInf.mpr fun f => Subring.mem_comap.mpr
    ⟨AddMonoidAlgebra.single (Finsupp.single 0 1) 1, ?_⟩
  have hx : (AddMonoidAlgebra.mapRingHom (Fin 2 →₀ ℤ) (Int.castRingHom ℚ))
      (AddMonoidAlgebra.single (Finsupp.single 0 1) 1) =
        (AddMonoidAlgebra.single (Finsupp.single 0 1) 1 : 𝕃 2) := by
    rw [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
    exact congrArg _ Int.cast_one
  change algebraMap (𝕃 2) RankTwo.K2 ((AddMonoidAlgebra.mapRingHom (Fin 2 →₀ ℤ)
      (Int.castRingHom ℚ)) (AddMonoidAlgebra.single (Finsupp.single 0 1) 1)) =
    (RankTwo.chartMap β ≫ Groupoid.inv (RankTwo.chartMap false)).pullback
      (algebraMap (𝕃 2) RankTwo.K2 (AddMonoidAlgebra.single (Finsupp.single 0 1) 1))
  rw [hx]
  cases β
  · rfl
  · exact RankTwo.rankTwoPullback_x0.symm

/-- Degenerate case: on the tautological space `θ(G, H)` every Laurent polynomial with integer
coefficients is good, so `L(X)` at any `α` contains the image of `ℤ[H]` in `ℚ(H)`.
Catalogue: qt-def-universally-laurent-polynomial-on-a-positive-space. -/
theorem range_le_goodLaurent_tautological (G : Type) [Groupoid.{0} G] [IsConnected G]
    (H : PositiveTorus) (α : G) :
    ((algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField).comp
      (AddMonoidAlgebra.mapRingHom H.Λ (Int.castRingHom ℚ))).range ≤
        (PositiveSpace.tautological G H).goodLaurent α := by
  rintro _ ⟨a, rfl⟩
  exact Subring.mem_iInf.mpr fun _ => Subring.mem_iInf.mpr fun _ => Subring.mem_comap.mpr ⟨a, rfl⟩

/-- The ring of good Laurent polynomials is the ring `universallyLaurentInt` of the module
`PositiveSpace`: the two definitions agree at every object. -/
theorem goodLaurent_eq_universallyLaurentInt (X : PositiveSpace.{0}) (α : X.G) :
    X.goodLaurent α = X.universallyLaurentInt α :=
  rfl

/-- Membership spelled out: `F` is good at `α` exactly when its pullback along every morphism
`f : β ⟶ α` of the coordinate groupoid is the image of a Laurent polynomial with integer
coefficients on the torus of `β`. -/
theorem mem_goodLaurent_iff (X : PositiveSpace.{0}) (α : X.G)
    (F : (torusScheme ℚ (X.ψ.obj α).Λ).functionField) :
    F ∈ X.goodLaurent α ↔ ∀ (β : X.G) (f : β ⟶ α),
      ∃ P : AddMonoidAlgebra ℤ (X.ψ.obj β).Λ,
        algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _
          (AddMonoidAlgebra.mapRingHom (X.ψ.obj β).Λ (Int.castRingHom ℚ) P) =
        PositiveBirationalIso.pullback (X.ψ.map f) F := by
  simp only [PositiveSpace.goodLaurent, Subring.mem_iInf, Subring.mem_comap, RingHom.mem_range]
  rfl

namespace RankOneX

/-- `𝔾_m = Spec ℚ[ℤ]` as a positive torus. -/
abbrev gm : PositiveTorus := { Λ := ℤ }

/-- `𝔾_m` as an object of the groupoid of positive birational isomorphisms. -/
abbrev gmB : PositiveTorus.Birational := gm

/-- The inversion `x ↦ x⁻¹` of `𝔾_m` (`X^v ↦ X^{-v}`), the cluster `𝒳`-mutation of rank one. -/
def gmInversion : gmB ⟶ gmB :=
  PositiveTorus.monomialIso (H₁ := gm) (H₂ := gm) (AddEquiv.neg ℤ)

/-- The inversion of `𝔾_m` is an involution on function fields. -/
theorem gmInversion_pullback_pullback (F : (torusScheme ℚ ℤ).functionField) :
    gmInversion.pullback (gmInversion.pullback F) = F := by
  change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) F) = F
  rw [← RingEquiv.trans_apply, latticeTorus.monomialPullback,
    ← IsFractionRing.ringEquivOfRingEquiv_comp]
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv.trans
      (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv = RingEquiv.refl _ := by
    ext x : 1
    exact (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).symm_apply_apply x
  rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]
  rfl

/-- The transition maps of the rank-one cluster `𝒳`-space: `𝟙` within a chart, else inversion. -/
def clusterXTransition : (a b : Bool) → (gmB ⟶ gmB)
  | true, true => 𝟙 gmB
  | false, false => 𝟙 gmB
  | _, _ => gmInversion

/-- The transitions of the rank-one cluster `𝒳`-space compose. -/
theorem clusterXTransition_comp (a b c : Bool) :
    clusterXTransition a b ≫ clusterXTransition b c = clusterXTransition a c := by
  refine PositiveBirationalIso.ext (RingEquiv.ext fun F => ?_)
  cases a <;> cases b <;> cases c
  all_goals
    try exact gmInversion_pullback_pullback F
  all_goals rfl

/-- The transitions are invariant under exchanging the two seeds. -/
theorem clusterXTransition_not (a b : Bool) :
    clusterXTransition (!a) (!b) = clusterXTransition a b := by
  cases a <;> cases b <;> rfl

/-- The inversion `x ↦ x⁻¹` on `ℤ[ℤ]`. -/
def invRing : AddMonoidAlgebra ℤ ℤ ≃+* AddMonoidAlgebra ℤ ℤ :=
  (AddMonoidAlgebra.domCongr ℤ ℤ (AddEquiv.neg ℤ)).toRingEquiv

/-- The inversion on `ℤ[ℤ]` commutes with `ℤ[ℤ] ⊆ ℚ[ℤ]`. -/
theorem mapRingHom_invRing (r : AddMonoidAlgebra ℤ ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (invRing r) =
      AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r) := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single v a =>
    simp only [invRing, RingEquiv.coe_mk, AddMonoidAlgebra.domCongr_single,
      AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
    exact (congrArg (AddMonoidAlgebra.map _) (AddMonoidAlgebra.domCongr_single _ _ _)).trans
      (AddMonoidAlgebra.map_single _ _ _)

/-- The structure map `R → K(Spec R)` is the germ at the generic point of a global section. -/
theorem algebraMap_eq_germ (r : AddMonoidAlgebra ℤ ℤ) :
    algebraMap (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField r =
      (torusScheme ℤ ℤ).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ ℤ))).inv r) :=
  rfl

/-- Composites of open immersions into an affine scheme with equal pullbacks on function fields
are equal. -/
theorem comp_eq_of_functionFieldPullback {Z Y₁ Y₂ : Scheme.{0}} [IsIntegral Z]
    [IrreducibleSpace Y₁] [IrreducibleSpace Y₂] {R : CommRingCat.{0}} [IrreducibleSpace (Spec R)]
    (p : Z ⟶ Y₁) (q : Y₁ ⟶ Spec R) (p' : Z ⟶ Y₂) (q' : Y₂ ⟶ Spec R) [IsOpenImmersion p]
    [hq : IsOpenImmersion q] [IsOpenImmersion p'] [hq' : IsOpenImmersion q']
    (h : ∀ F, p.functionFieldPullback.hom (q.functionFieldPullback.hom F) =
      p'.functionFieldPullback.hom (q'.functionFieldPullback.hom F)) : p ≫ q = p' ≫ q' := by
  refine ext_of_germ _ _ fun x => ?_
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, appTop_germ, appTop_germ, appTop_germ, appTop_germ]
  exact h _

/-- Composites of flat morphisms into an affine scheme with equal pullbacks on function fields
are equal. -/
theorem comp_eq_of_flatFunctionFieldPullback {Z Y₁ Y₂ : Scheme.{0}} [IsIntegral Z]
    [IrreducibleSpace Y₁] [IrreducibleSpace Y₂] {R : CommRingCat.{0}} [IrreducibleSpace (Spec R)]
    (p : Z ⟶ Y₁) (q : Y₁ ⟶ Spec R) (p' : Z ⟶ Y₂) (q' : Y₂ ⟶ Spec R) [Flat p] [hq : Flat q]
    [Flat p'] [hq' : Flat q']
    (h : ∀ F, p.flatFunctionFieldPullback.hom (q.flatFunctionFieldPullback.hom F) =
      p'.flatFunctionFieldPullback.hom (q'.flatFunctionFieldPullback.hom F)) :
    p ≫ q = p' ≫ q' := by
  refine ext_of_germ _ _ fun x => ?_
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, appTop_germ_flat, appTop_germ_flat, appTop_germ_flat,
    appTop_germ_flat]
  exact h _

/-- The rank-one cluster `𝒳`-space (FG, *Cluster ensembles*, §1.1 and Definition 1.3): two
charts `𝔾_m`, related by the mutation `x ↦ x⁻¹`. -/
def clusterXRankOne : PositiveSpace.{0} where
  G := Chaotic Bool
  ψ :=
    { obj := fun _ => gmB
      map := fun {a b} _ => clusterXTransition a b
      map_id := by rintro (_ | _) <;> rfl
      map_comp := fun {a b c} _ _ => (clusterXTransition_comp a b c).symm }

/-- The base chart `false` of the rank-one cluster `𝒳`-space. -/
def base : clusterXRankOne.G := Chaotic.of false

/-- The comparison `K(Spec ℤ[ℤ]) ≃ ℚ(x)` of function fields. -/
abbrev ffe : (torusScheme ℤ ℤ).functionField ≃+* (torusScheme ℚ ℤ).functionField :=
  latticeTorus.functionFieldEquiv ℤ

/-- `ℤ[ℤ]` is a domain with fraction field `K(Spec ℤ[ℤ])`. -/
instance isFractionRing_laurentInt :
    IsFractionRing (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℤ ℤ))

/-- The inversion `x ↦ x⁻¹` of the scheme `𝔾_m = Spec ℤ[ℤ]`. -/
def gmInv : torusScheme ℤ ℤ ⟶ torusScheme ℤ ℤ :=
  Spec.map (RingEquiv.toCommRingCatIso invRing).hom

/-- The inversion of `𝔾_m` is an isomorphism. -/
instance isIso_gmInv : IsIso gmInv := by unfold gmInv; infer_instance

/-- The inversion of `𝔾_m` pulls functions back by `x ↦ x⁻¹`, read on `ℚ(x)`. -/
theorem gmInv_functionFieldPullback (F : (torusScheme ℤ ℤ).functionField) :
    ffe (gmInv.functionFieldPullback.hom F) = gmInversion.pullback (ffe F) := by
  have : ffe.toRingHom.comp gmInv.functionFieldPullback.hom =
      gmInversion.pullback.toRingHom.comp ffe.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℤ ℤ))
      (RingHom.ext fun r => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have hg : gmInv.functionFieldPullback.hom (algebraMap _ _ r) =
        algebraMap _ _ (invRing r) := by
      rw [algebraMap_eq_germ, algebraMap_eq_germ, ← appTop_germ]
      congr 1
      change ((Scheme.ΓSpecIso _).inv ≫ gmInv.appTop) r = _
      rw [gmInv, ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    rw [hg, functionFieldEquiv_algebraMap, functionFieldEquiv_algebraMap, mapRingHom_invRing]
    exact (latticeTorus.monomialPullback_algebraMap (AddEquiv.neg ℤ) _).symm
  exact RingHom.congr_fun this F

/-- The inversion of `𝔾_m` on `K(Spec ℤ[ℤ])`, through the comparison with `ℚ(x)`. -/
theorem gmInv_functionFieldPullback' (F : (torusScheme ℤ ℤ).functionField) :
    gmInv.functionFieldPullback.hom F = ffe.symm (gmInversion.pullback (ffe F)) :=
  ffe.eq_symm_apply.2 (gmInv_functionFieldPullback F)

/-- The charts of `X*`: `false ↦ 𝟙`, `true ↦ x ↦ x⁻¹`. -/
def chartOf : Bool → (torusScheme ℤ ℤ ⟶ torusScheme ℤ ℤ)
  | true => gmInv
  | false => 𝟙 _

/-- The charts of `X*` are open immersions. -/
instance chartOf_isOpenImmersion (b : Bool) : IsOpenImmersion (chartOf b) := by
  cases b <;> dsimp [chartOf] <;> infer_instance

/-- The charts of `X*`, indexed by the universal covering groupoid, are open immersions. -/
instance chartOf_fst_isOpenImmersion (c : Σ α : clusterXRankOne.G, α ⟶ base) :
    IsOpenImmersion (chartOf c.1) :=
  chartOf_isOpenImmersion c.1

/-- The charts of `X*` are related by the transitions: `ψ*_b^* = ψ_{b,a}^* ∘ ψ*_a^*`. -/
theorem chartOf_pullback (a b : Bool) (F : (torusScheme ℤ ℤ).functionField) :
    ffe ((chartOf b).functionFieldPullback.hom F) =
      (clusterXTransition b a).pullback (ffe ((chartOf a).functionFieldPullback.hom F)) := by
  cases a <;> cases b <;>
    simp only [chartOf, functionFieldPullback_id, gmInv_functionFieldPullback]
  all_goals
    try exact (gmInversion_pullback_pullback _).symm
  all_goals rfl

/-- The charts, read as embeddings of `X**`, are compatible: `i_a^* = i_b^* ∘ ψ_{b,a}^*`. -/
theorem chartOf_compatible (a b : Bool) (F : (torusScheme ℤ ℤ).functionField) :
    (chartOf a).functionFieldPullback.hom F =
      (chartOf b).functionFieldPullback.hom
        (ffe.symm ((clusterXTransition b a).pullback (ffe F))) := by
  cases a <;> cases b <;>
    simp only [chartOf, functionFieldPullback_id, gmInv_functionFieldPullback',
      RingEquiv.apply_symm_apply]
  · exact (ffe.symm_apply_apply F).symm
  · exact (ffe.symm_apply_apply F).symm.trans
      (congrArg ffe.symm (gmInversion_pullback_pullback (ffe F))).symm
  · rfl
  · rfl

/-- The swap `a ↦ ¬a` of the two seeds of the rank-one cluster `𝒳`-space. -/
def seedSwap : clusterXRankOne.G ⥤ clusterXRankOne.G where
  obj a := Chaotic.of (!(show Bool from a))
  map _ := Chaotic.hom _ _

end RankOneX

open RankOneX in
/-- `X* = 𝔾_m` for the rank-one cluster `𝒳`-space (FG, *Moduli of local systems*, Lemma 4.2):
the two charts `𝔾_m = Spec ℤ[ℤ]` glued along the mutation `x ↦ x⁻¹`, an isomorphism, so the
gluing is `𝔾_m` over `ℤ` with charts `𝟙` (chart `false`) and `x ↦ x⁻¹` (chart `true`).
Catalogue: qt-con-construction-of-the-scheme-x-by-gluing-coordinate-tori. -/
def xStarA1_prepWitness : clusterXRankOne.GluedScheme base where
  toScheme := torusScheme ℤ ℤ
  chart c := chartOf c.1
  isOpenImmersion c := chartOf_isOpenImmersion c.1
  iSup_opensRange := eq_top_iff.2 fun x _ =>
    TopologicalSpace.Opens.mem_iSup.2 ⟨⟨base, 𝟙 base⟩, x, rfl⟩
  pullback_chart c d F := chartOf_pullback c.1 d.1 F
  maximal c d U _ φ _ hφ :=
    comp_eq_of_functionFieldPullback (R := .of (AddMonoidAlgebra ℤ ℤ)) U.ι (chartOf d.1) φ
      (chartOf c.1) (hq := chartOf_isOpenImmersion d.1) (hq' := chartOf_isOpenImmersion c.1)
      fun F => (congrArg U.ι.functionFieldPullback.hom
        (ffe.eq_symm_apply.2 (chartOf_pullback c.1 d.1 F))).trans (hφ _).symm

open RankOneX in
/-- `X** = 𝔾_m` for the rank-one cluster `𝒳`-space (FG, *Moduli of local systems*, §4.4): the
embeddings `𝟙` (chart `false`) and `x ↦ x⁻¹` (chart `true`) of `𝔾_m = Spec ℤ[ℤ]` are compatible
with the mutation, and every integral scheme with compatible embeddings (flat monomorphisms) into
both charts factors through chart `false`.
Catalogue: qt-def-the-scheme-x-and-its-universal-property. -/
def xStarStarA1_prepWitness : clusterXRankOne.CoreScheme base where
  toScheme := torusScheme ℤ ℤ
  embed c := chartOf c.1
  flat c := inferInstanceAs (Flat (chartOf c.1))
  mono c := inferInstanceAs (Mono (chartOf c.1))
  isCompatible c d F := chartOf_compatible c.1 d.1 F
  universal Z _ j _ _ hj := by
    refine ⟨j ⟨base, 𝟙 base⟩, fun c => ?_, fun u hu =>
      (Category.comp_id u).symm.trans (hu ⟨base, 𝟙 base⟩)⟩
    obtain ⟨a, f⟩ := c
    cases a
    · exact Category.comp_id _
    · refine (comp_eq_of_flatFunctionFieldPullback (R := .of (AddMonoidAlgebra ℤ ℤ))
        (j ⟨base, 𝟙 base⟩) gmInv (j ⟨Chaotic.of true, f⟩) (𝟙 (torusScheme ℤ ℤ))
        (hq := inferInstanceAs (Flat (chartOf true)))
        (hq' := inferInstanceAs (Flat (chartOf false))) fun F => ?_).trans (Category.comp_id _)
      exact (congrArg (j ⟨base, 𝟙 base⟩).flatFunctionFieldPullback.hom
        (gmInv_functionFieldPullback' F)).trans
          ((hj ⟨Chaotic.of true, f⟩ ⟨base, 𝟙 base⟩ F).symm.trans
            (congrArg (j ⟨Chaotic.of true, f⟩).flatFunctionFieldPullback.hom
              (flatFunctionFieldPullback_id F).symm))

open RankOneX in
/-- The automorphism of the rank-one cluster `𝒳`-space exchanging its two seeds (an element of
the cluster modular group, FG, *Cluster ensembles*, §1.1 and §2): the functor `seedSwap` on the
coordinate groupoid, with identity components `𝔾_m → 𝔾_m`. In coordinates it is `x ↦ x⁻¹`.
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
def clusterXSwap_prepWitness : clusterXRankOne.Hom clusterXRankOne where
  μ := seedSwap
  m :=
    { app := fun _ => 𝟙 gm
      naturality := fun a b _ => by
        change PositiveTorus.Birational.toPos.map (clusterXTransition a b) ≫ 𝟙 gm =
          𝟙 gm ≫ PositiveTorus.Birational.toPos.map (clusterXTransition (!a) (!b))
        exact (Category.comp_id _).trans
          ((congrArg _ (clusterXTransition_not a b).symm).trans (Category.id_comp _).symm) }

/-- The seed swap is a strict (monomial) morphism.
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
theorem clusterXSwap_prepWitness_isStrict : clusterXSwap_prepWitness.IsStrict :=
  fun _ => ⟨AddMonoidHom.id _, fun _ => rfl⟩

/-- The seed swap moves the base seed: its functor on coordinate groupoids is not the identity.
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
theorem clusterXSwap_prepWitness_obj_base :
    clusterXSwap_prepWitness.μ.obj RankOneX.base ≠ RankOneX.base :=
  fun h => Bool.noConfusion (h : (true : Bool) = false)

end SchemeSanity

namespace SchemeSanity

/-- The element `δ(2, 2, 1)` of `K_A` for the rank-three seed. -/
def beta3 : seed3.toLatticeSeed.kernelLattice :=
  ⟨seed3.toLatticeSeed.delta ![2, 2, 1], delta_mem_kernelLattice_seed3⟩

/-- Test (formula (35)): for the rank-three seed, `H_A` carries two distinct cocharacters, the
cocharacter `φ_β` of `β = δ(2, 2, 1) ∈ K_A` and the trivial one, so `H_A` is not the trivial torus
`Spec ℤ` (which has exactly one morphism from `𝔾_m`) nor the empty scheme (which has none).
Catalogue: qt-def-the-torus-ha-and-its-action-on-the-seed-a-torus. -/
theorem haTorus_cocharacter_ne_seed3 :
    (latticeTorus.cocharacter ℤ (Dual.eval ℤ _ beta3) :
      torusScheme ℤ ℤ ⟶ LatticeSeed.haTorus seed3.toLatticeSeed) ≠
        latticeTorus.cocharacter ℤ 0 := by
  intro h
  unfold latticeTorus.cocharacter at h
  have h1 := Spec.map_injective h
  have h2 : ∀ φ : Dual ℤ seed3.toLatticeSeed.kernelLattice, φ beta3 = 0 := by
    intro φ
    have := congrArg (fun g => g.hom (AddMonoidAlgebra.single φ (1 : ℤ))) h1
    simp [AddMonoidAlgebra.mapDomainRingHom] at this
    rw [← LaurentPolynomial.T_zero] at this
    by_contra hne
    have h3 := congrArg (fun q => q.coeff (φ beta3)) this
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single] at h3
    simp [hne, Ne.symm hne] at h3
  have : Module.Free ℤ seed3.toLatticeSeed.kernelLattice :=
    Module.Free.of_basis (Submodule.basisOfPid seed3.toLatticeSeed.quasidualBasis.dualBasis _).2
  have hβ : beta3 = 0 := (Module.forall_dual_apply_eq_zero_iff ℤ _).mp h2
  have h4 : seed3.toLatticeSeed.delta ![2, 2, 1] = 0 := congrArg Subtype.val hβ
  rw [LinearEquiv.map_eq_zero_iff] at h4
  simpa using congrFun h4 0

/-- Agreement (formula (33)): the right kernel of the form of a seed is Mathlib's kernel
`LinearMap.ker` of the exchange matrix acting on integer vectors, `{β | ∑_j ε_ij β_j = 0}`.
Catalogue: qt-def-right-kernel-of-the-form-on. -/
theorem rightKernel_eq_ker_mulVec {n : ℕ} (s : Seed (Fin n)) :
    s.toLatticeSeed.rightKernel =
      LinearMap.ker ((Matrix.mulVecLin s.ε).restrictScalars ℤ ∘ₗ
        LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap (Fin n)) := by
  ext l
  have key : ∀ a, ((Matrix.mulVecLin s.ε).restrictScalars ℤ ∘ₗ
      LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap (Fin n)) l a =
        ∑ b, (l b : ℚ) * s.ε a b := by
    intro a
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [LatticeSeed.rightKernel, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    funext a
    have h0 := LinearMap.congr_fun h (Pi.single a 1)
    rw [LinearMap.flip_apply, bracket_toLatticeSeed, LinearMap.zero_apply] at h0
    rw [Pi.zero_apply, key a]
    simpa [Pi.single_apply] using h0
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.flip_apply, bracket_toLatticeSeed, LinearMap.zero_apply]
    have h1 : ∀ a, ∑ b, (l b : ℚ) * s.ε a b = 0 := fun a => by
      rw [← key a, h, Pi.zero_apply]
    calc ∑ a, ∑ b, (v a : ℚ) * l b * s.ε a b = ∑ a, (v a : ℚ) * ∑ b, (l b : ℚ) * s.ε a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = 0 := Finset.sum_eq_zero fun a _ => by rw [h1 a, mul_zero]

end SchemeSanity

namespace SchemeSanity

/-- The torus of rank zero, a point. -/
abbrev rankZeroTorus : PositiveTorus := { Λ := PUnit }

/-- The torus of rank one. -/
abbrev lineTorus : PositiveTorus := { Λ := ℤ }

/-- The constants `ℚ[0] → ℚ[ℤ]`. -/
def constLaurent : AddMonoidAlgebra ℚ PUnit →+* AddMonoidAlgebra ℚ ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (0 : PUnit →+ ℤ)

theorem constLaurent_injective : Function.Injective constLaurent :=
  AddMonoidAlgebra.mapDomain_injective fun _ _ _ => rfl

theorem coeff_constLaurent_nonneg {a : AddMonoidAlgebra ℚ PUnit} (ha : ∀ v, 0 ≤ a.coeff v)
    (w : ℤ) : 0 ≤ (constLaurent a).coeff w := by
  change 0 ≤ (AddMonoidAlgebra.mapDomain (fun _ : PUnit => (0 : ℤ)) a).coeff w
  rw [AddMonoidAlgebra.coeff_mapDomain]
  by_cases hw : w ∈ Set.range fun _ : PUnit => (0 : ℤ)
  · obtain ⟨n, rfl⟩ := hw
    rw [Finsupp.mapDomain_apply fun _ _ _ => rfl]
    exact ha n
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]

/-- The inclusion of the constants in the function field of the line. -/
def constField :
    (torusScheme ℚ PUnit).functionField →+* (torusScheme ℚ ℤ).functionField :=
  IsFractionRing.lift (A := AddMonoidAlgebra ℚ PUnit)
    (K := (torusScheme ℚ PUnit).functionField)
    (g := (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField).comp constLaurent)
    ((IsFractionRing.injective _ _).comp constLaurent_injective)

theorem mapsTo_constField :
    Set.MapsTo constField rankZeroTorus.positiveFunctions lineTorus.positiveFunctions := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  refine ⟨constLaurent a, constLaurent b, (map_ne_zero_iff _ constLaurent_injective).2 ha,
    (map_ne_zero_iff _ constLaurent_injective).2 hb, coeff_constLaurent_nonneg ha',
    coeff_constLaurent_nonneg hb', ?_⟩
  have e (r : AddMonoidAlgebra ℚ PUnit) :
      constField (algebraMap _ _ r) = algebraMap _ _ (constLaurent r) :=
    IsFractionRing.lift_algebraMap _ _
  rw [← e, ← e, ← map_mul, h]

/-- The projection of `𝔾_m` onto a point as a positive map. -/
def toPointMap : PositiveMap lineTorus rankZeroTorus where
  pullback f := ⟨constField f, mapsTo_constField f.2⟩
  map_add' _ _ _ e := by simp only [e, map_add]
  map_mul' _ _ _ e := by simp only [e, map_mul]

/-- Morphisms need not be invertible: `𝔾_m` maps onto a point.
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
theorem exists_hom_line_point : Nonempty
    ((PositiveSpace.tautological (Chaotic Unit) lineTorus).Hom
      (PositiveSpace.tautological (Chaotic Unit) rankZeroTorus)) :=
  ⟨tautHom toPointMap⟩

/-- Every positive space has an identity morphism: identity functor and identity components.
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
theorem exists_hom_id (X : PositiveSpace) :
    ∃ F : X.Hom X, F.μ = 𝟭 X.G ∧ ∀ α, HEq (F.m.app α)
      (𝟙 (PositiveTorus.Birational.toPos.obj (X.ψ.obj α))) :=
  ⟨{ μ := 𝟭 X.G
     m := { app := fun _ => 𝟙 _
            naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm } },
    rfl, fun _ => HEq.rfl⟩

/-- Morphisms compose: the functors compose and the component at `α` of the composite is the
component of the first at `α` followed by that of the second at `μ α`.
Catalogue: qt-def-morphism-of-positive-spaces-and-monomial-strict-morphism. -/
theorem exists_hom_comp {X Y Z : PositiveSpace} (F : X.Hom Y) (F' : Y.Hom Z) :
    ∃ H : X.Hom Z, H.μ = F.μ ⋙ F'.μ ∧
      ∀ α, HEq (H.m.app α) (F.m.app α ≫ F'.m.app (F.μ.obj α)) :=
  ⟨{ μ := F.μ ⋙ F'.μ
     m :=
      { app := fun α => F.m.app α ≫ F'.m.app (F.μ.obj α)
        naturality := fun a b f =>
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (F.m.naturality f)).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (F'.m.naturality (F.μ.map f))).trans
              (Category.assoc _ _ _).symm))) } },
    rfl, fun _ => HEq.rfl⟩

end SchemeSanity

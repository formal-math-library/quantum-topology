import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Unipotent
import Canon.AlgebraicGeometry.Group.Unipotent.Sanity
import Canon.NumberTheory.Automorphic.TraceFormula.Setup.Sanity

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGroup TraceFormula Polynomial
open NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic.GL2Model
open scoped TensorProduct

noncomputable section

namespace OrbitalIntegralUnipotentSanity

/-- The constant group functor `1` over `ℚ`. -/
def pointGroup : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The morphism `𝔾_m → 1`. -/
def gmToPoint : multiplicativeGroup ℚ ⟶ pointGroup where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- `𝔾_m(ℚ)` read as `ℚˣ`. -/
def gmQ (x : (multiplicativeGroup ℚ).obj (.of ℚ ℚ)) : ℚˣ := x

/-- The sign character `ℤˣ → ℚˣ`. -/
def sgn : ℤˣ → (multiplicativeGroup ℚ).obj (.of ℚ ℚ) := fun u =>
  Units.map (Int.castRingHom ℚ).toMonoidHom u

/-- `𝔾_m(id)` is the identity of `ℚˣ`. -/
theorem gm_map_one (σ : ℤˣ) (x : (multiplicativeGroup ℚ).obj (.of ℚ ℚ)) :
    ((multiplicativeGroup ℚ).map (CommAlgCat.ofHom
      (((1 : ℤˣ →* (ℚ ≃ₐ[ℚ] ℚ)) σ : ℚ ≃ₐ[ℚ] ℚ) : ℚ →ₐ[ℚ] ℚ))).hom x = x :=
  Units.ext rfl

/-- `sgn(1) = 1`. -/
theorem sgn_one : gmQ (sgn 1) = 1 := map_one (Units.map (Int.castRingHom ℚ).toMonoidHom)

/-- `sgn(-1) = -1`. -/
theorem sgn_neg_one : gmQ (sgn (-1)) = -1 := Units.ext (by simp [sgn, gmQ])

/-- Degenerate: `1 ∈ U` for every group functor. -/
theorem one_mem_unipotentVariety {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    (1 : G.obj (.of K K)) ∈ unipotentVariety G :=
  AlgebraicGeometry.UnipotentSanity.isUnipotentPoint_one G

/-- `-1 ∈ GL_1(ℚ)` is not in `U`. -/
theorem gl1_neg_one_not_mem_unipotentVariety :
    (show (Module.generalLinearGroupFunctor ℚ (Fin 1 → ℚ)).obj (.of ℚ ℚ) from
      (-1 : LinearMap.GeneralLinearGroup ℚ (ℚ ⊗[ℚ] (Fin 1 → ℚ)))) ∉
      unipotentVariety (Module.generalLinearGroupFunctor ℚ (Fin 1 → ℚ)) :=
  AlgebraicGeometry.UnipotentSanity.neg_one_not_isUnipotentPoint

/-- Degenerate: the class of `1` is a unipotent orbit. -/
theorem mk_one_mem_unipotentOrbits {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    ConjClasses.mk (1 : G.obj (.of K K)) ∈ unipotentOrbits G := by
  show (ConjClasses.mk _).carrier ⊆ _
  intro x hx
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
    isConj_one_right] at hx
  rw [hx]
  exact one_mem_unipotentVariety G

/-- The class of `-1 ∈ GL_1(ℚ)` is not a unipotent orbit. -/
theorem gl1_mk_neg_one_not_mem_unipotentOrbits :
    ConjClasses.mk (show (Module.generalLinearGroupFunctor ℚ (Fin 1 → ℚ)).obj (.of ℚ ℚ) from
      (-1 : LinearMap.GeneralLinearGroup ℚ (ℚ ⊗[ℚ] (Fin 1 → ℚ)))) ∉
      unipotentOrbits (Module.generalLinearGroupFunctor ℚ (Fin 1 → ℚ)) := fun h => by
  rw [unipotentOrbits, Set.mem_ofPred_eq] at h
  exact gl1_neg_one_not_mem_unipotentVariety (h ConjClasses.mem_carrier_mk)

/-- In a group of rank `2` with `dim 𝔤 = 4` (e.g. `GL₂`), `1` is not regular: `Ad 1 - 1 = 0`
has characteristic polynomial `t⁴`, whose `t²`-coefficient is `0`. -/
theorem one_not_mem_torusRegularLocus {Γ : Type*} [Group Γ] (Ad : Representation ℚ Γ (Fin 4 → ℚ))
    (T : Subgroup Γ) : (1 : Γ) ∉ Ad.torusRegularLocus 2 T := by
  rintro ⟨-, h⟩
  change IsUnit ((LinearMap.charpoly (Ad 1 - 1)).coeff 2) at h
  rw [map_one, sub_self, LinearMap.charpoly_zero, Module.finrank_fin_fun, coeff_X_pow] at h
  simp at h

/-- Characterisation: for a torus (`Ad` trivial on `𝔤` of dimension `r` = the rank) every element
of `T` is regular: `T_reg = T`. -/
theorem torusRegularLocus_trivial {Γ : Type*} [Group Γ] (r : ℕ) (T : Subgroup Γ) :
    (Representation.trivial ℚ Γ (Fin r → ℚ)).torusRegularLocus r T = T := by
  ext γ
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change IsUnit ((LinearMap.charpoly (Representation.trivial ℚ Γ (Fin r → ℚ) γ - 1)).coeff r)
  rw [show Representation.trivial ℚ Γ (Fin r → ℚ) γ - 1 = 0 from
    LinearMap.ext fun v => by simp, LinearMap.charpoly_zero,
    Module.finrank_fin_fun, coeff_X_pow_self]
  exact isUnit_one

/-- Degenerate: for `I₀ = G` (`γ₀` central) the kernel is trivial and `c(γ₀) = 1`, whatever the
places. -/
theorem kottwitzConstant_id {k L : Type u} [Field k] [Field L] [Algebra k L] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (ρ : Γ →* (L ≃ₐ[k] L)) {V : Type*}
    (Lv : V → Type u) [∀ v, Field (Lv v)] [∀ v, Algebra k (Lv v)] (Γv : V → Type*)
    [∀ v, Group (Γv v)] (ρv : ∀ v, Γv v →* (Lv v ≃ₐ[k] Lv v)) (e : ∀ v, L →ₐ[k] Lv v)
    (ι : ∀ v, Γv v →* Γ) : kottwitzConstant G G (𝟙 G) ρ Lv Γv ρv e ι = 1 := by
  unfold kottwitzConstant
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨Quot.mk _ ⟨fun _ => 1, @continuous_const _ _ _ ⊥ _,
    fun σ τ => by simp, ⟨1, fun σ => by simp⟩, fun v => ⟨1, fun σ => by simp⟩⟩⟩⟩
  induction x using Quot.ind with | mk a => ?_
  induction y using Quot.ind with | mk b => ?_
  apply Quot.sound
  obtain ⟨p, hp⟩ := a.2.2.2.1
  obtain ⟨q, hq⟩ := b.2.2.2.1
  refine ⟨p * q⁻¹, fun σ => ?_⟩
  have hx : a.1 σ = p * ((G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom p)⁻¹ := by
    have h := hp σ
    change (1 : G.obj (CommAlgCat.of k L)) =
      p⁻¹ * a.1 σ * (G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom p at h
    calc a.1 σ = p * (p⁻¹ * a.1 σ * (G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom p) *
          ((G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom p)⁻¹ := by group
      _ = _ := by rw [← h, mul_one]
  have hy : b.1 σ = q * ((G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom q)⁻¹ := by
    have h := hq σ
    change (1 : G.obj (CommAlgCat.of k L)) =
      q⁻¹ * b.1 σ * (G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom q at h
    calc b.1 σ = q * (q⁻¹ * b.1 σ * (G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom q) *
          ((G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom q)⁻¹ := by group
      _ = _ := by rw [← h, mul_one]
  rw [hx, hy, map_mul, map_inv]
  group

/-- `𝔾_m` over `ℚ`, `ℤˣ` acting trivially on `L = ℚ`, `G = 1`, no places: the kernel is
`H¹ = Hom(ℤˣ, ℚˣ) = {1, sgn}`, so `c = 2`. -/
theorem kottwitzConstant_gm_two :
    letI : TopologicalSpace ℤˣ := ⊥
    kottwitzConstant (multiplicativeGroup ℚ) pointGroup gmToPoint (1 : ℤˣ →* (ℚ ≃ₐ[ℚ] ℚ))
      (V := PEmpty.{1}) (fun _ => ℚ) (fun _ => PUnit.{1}) (fun _ => 1) (fun _ => AlgHom.id ℚ ℚ)
      (fun _ => 1) = 2 := by
  try intro _
  unfold kottwitzConstant
  rw [Nat.card_eq_two_iff]
  have hrel : ∀ a b : ℤˣ → (multiplicativeGroup ℚ).obj (.of ℚ ℚ),
      Cohomologous (multiplicativeGroup ℚ) (1 : ℤˣ →* (ℚ ≃ₐ[ℚ] ℚ)) a b → a = b := by
    rintro a b ⟨m, hm⟩
    funext σ
    have h := hm σ
    rw [gm_map_one] at h
    exact (h.trans (show (gmQ m)⁻¹ * gmQ (a σ) * gmQ m = gmQ (a σ) by
      rw [mul_comm (gmQ m)⁻¹, inv_mul_cancel_right])).symm
  refine ⟨Quot.mk _ ⟨fun _ => 1, continuous_bot, fun σ τ => by rw [gm_map_one, mul_one],
      ⟨1, fun _ => rfl⟩, fun v => v.elim⟩,
    Quot.mk _ ⟨sgn, continuous_bot, fun σ τ => by
      rw [gm_map_one]; exact map_mul (Units.map (Int.castRingHom ℚ).toMonoidHom) σ τ,
      ⟨1, fun _ => rfl⟩, fun v => v.elim⟩, fun h => ?_, ?_⟩
  · have h' : (1 : ℚˣ) = gmQ (sgn (-1)) :=
      congrArg (Quot.lift (fun a => a.1 (-1)) fun a b h => congrFun (hrel _ _ h) _) h
    rw [sgn_neg_one] at h'
    exact absurd (congrArg Units.val h') (by norm_num)
  · refine Set.eq_univ_of_forall fun q => ?_
    induction q using Quot.ind with | mk a => ?_
    have ha := a.2.2.1
    have h1 : a.1 1 = 1 := by
      have := ha 1 1
      rw [mul_one, gm_map_one] at this
      exact mul_left_cancel (this.symm.trans (mul_one (a.1 1)).symm)
    have h2 : gmQ (a.1 (-1)) * gmQ (a.1 (-1)) = 1 := by
      have := ha (-1) (-1)
      rw [show ((-1 : ℤˣ) * -1) = 1 from Units.ext (by norm_num), h1, gm_map_one] at this
      exact this.symm
    have h3 : (gmQ (a.1 (-1)) : ℚ) = 1 ∨ (gmQ (a.1 (-1)) : ℚ) = -1 :=
      mul_self_eq_one_iff.mp (show (gmQ (a.1 (-1)) : ℚ) * (gmQ (a.1 (-1)) : ℚ) = 1 by
        rw [← Units.val_mul, h2, Units.val_one])
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h3 with h3 | h3
    · refine Or.inl (congrArg (Quot.mk _) (Subtype.ext (funext fun u => ?_)))
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact h1
      · exact (show gmQ (a.1 (-1)) = 1 from Units.ext (h3.trans Units.val_one.symm))
    · refine Or.inr (congrArg (Quot.mk _) (Subtype.ext (funext fun u => ?_)))
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact h1.trans sgn_one.symm
      · exact (show gmQ (a.1 (-1)) = -1 from Units.ext (h3.trans (by simp))).trans
          sgn_neg_one.symm

/-- Agreement (`Nat.card`): in the example above `c` is the cardinality of the two-element kernel
`{1, sgn}`, i.e. `Nat.card Bool`. -/
theorem kottwitzConstant_gm_eq_card_bool :
    letI : TopologicalSpace ℤˣ := ⊥
    kottwitzConstant (multiplicativeGroup ℚ) pointGroup gmToPoint (1 : ℤˣ →* (ℚ ≃ₐ[ℚ] ℚ))
      (V := PEmpty.{1}) (fun _ => ℚ) (fun _ => PUnit.{1}) (fun _ => 1) (fun _ => AlgHom.id ℚ ℚ)
      (fun _ => 1) = Nat.card Bool := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  exact kottwitzConstant_gm_two

/-- Classes `0, 1` with coefficients `a = 1, 2` against the identity character give
`I_orb(1) = 1 + 2 = 3`. -/
theorem orbitalComponent_pair :
    orbitalComponent ({0, 1} : Set ℕ) (fun n => (n : ℂ) + 1) (fun _ => LinearMap.id)
      (fun _ => (Set.toFinite _).inter_of_left _) (1 : ℂ) = 3 := by
  show ∑ᶠ γ ∈ ({0, 1} : Set ℕ), ((γ : ℂ) + 1) * (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 = 3
  rw [finsum_mem_pair (by norm_num : (0 : ℕ) ≠ 1)]
  norm_num

/-- Characterisation: over a single class `γ`, `I_orb(f) = a(γ) f_G(γ)`. -/
theorem orbitalComponent_singleton {Γ H : Type*} [AddCommGroup H] [Module ℂ H] (γ : Γ)
    (a : Γ → ℂ) (Θ : Γ → Module.Dual ℂ H) (f : H) :
    orbitalComponent {γ} a Θ (fun _ => (Set.finite_singleton γ).inter_of_left _) f =
      a γ * Θ γ f := by
  show ∑ᶠ γ' ∈ ({γ} : Set Γ), a γ' * Θ γ' f = _
  exact finsum_mem_singleton

/-- Degenerate: `∅` is a discrete support set of the zero coefficient. -/
theorem isDiscreteSupport_empty {Γ X : Type*} [TopologicalSpace X] (cls : Γ → Set X)
    (A : Set Γ) : IsDiscreteSupport cls A 0 ∅ :=
  ⟨Set.empty_subset _, by simp, locallyFinite_of_finite _⟩

/-- Non-instance: infinitely many classes at the same point `0 ∈ ℝ` are not locally finite. -/
theorem not_isDiscreteSupport_const :
    ¬ IsDiscreteSupport (fun _ : ℕ => ({0} : Set ℝ)) Set.univ 1 Set.univ := by
  rintro ⟨-, -, h⟩
  obtain ⟨t, ht, hfin⟩ := h 0
  have h0 : (0 : ℝ) ∈ t := mem_of_mem_nhds ht
  have hu : (Set.univ : Set (Set.univ : Set ℕ)).Finite := hfin.subset fun _ _ => ⟨0, rfl, h0⟩
  have := Set.finite_univ_iff.mp hu
  have := Finite.of_equiv _ (Equiv.Set.univ ℕ)
  exact not_finite ℕ

/-- Non-instance: a set missing part of the support of the coefficient. -/
theorem not_isDiscreteSupport_empty_one {X : Type*} [TopologicalSpace X] (cls : ℕ → Set X) :
    ¬ IsDiscreteSupport cls Set.univ 1 ∅ := fun ⟨_, h, _⟩ =>
  h (show (0 : ℕ) ∈ Function.support (1 : ℕ → ℂ) by simp)

end OrbitalIntegralUnipotentSanity

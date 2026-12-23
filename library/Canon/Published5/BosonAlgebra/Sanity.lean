import Canon.Lemmas.TensorCat.FullCentre.Existence
import Canon.Lemmas.TensorCat.Unitary.BosonAlgebra
import Canon.Published5.BosonAlgebra
import Canon.TensorCat.Condensable
import Canon.TensorCat.Witnesses.ChargeFluxRep

/-!
# Tests for the algebra of a boson
-/

namespace Published5

open CategoryTheory MonoidalCategory MonObj Limits TensorCat

universe w v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
variable [HasBinaryBiproducts C] [BraidedCategory C]
variable {X : C} (ε : X ⊗ X ≅ 𝟙_ C) (h : (β_ X X).hom = 𝟙 (X ⊗ X))

omit [BraidedCategory C] in
/-- The morphism `𝟙 ⊕ X ⟶ B` that a morphism `f : X ⟶ B` with square `ε` defines is
multiplicative. -/
theorem BosonAlgebra.mul_desc {B : C} [MonObj B] {f : X ⟶ B}
    (hf : (f ⊗ₘ f) ≫ μ[B] = ε.hom ≫ η[B]) :
    BosonAlgebra.mul ε.hom ≫ biprod.desc η[B] f =
      (biprod.desc η[B] f ⊗ₘ biprod.desc η[B] f) ≫ μ[B] := by
  refine BosonAlgebra.map_biprod_hom_ext (tensorRight _) ?_ ?_ <;>
    refine BosonAlgebra.map_biprod_hom_ext (tensorLeft _) ?_ ?_ <;>
    dsimp only [Functor.flip_obj_map, curriedTensor_map_app, curriedTensor_obj_map] <;>
    rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]
  · rw [reassoc_of% (BosonAlgebra.inl_inl_mul ε.hom), biprod.inl_desc,
      IsBosonSum.one_tensorHom_one_comp_mul]
  · rw [reassoc_of% (BosonAlgebra.inl_inr_mul ε.hom), biprod.inl_desc, biprod.inr_desc,
      IsBosonSum.one_tensorHom_comp_mul]
  · rw [reassoc_of% (BosonAlgebra.inr_inl_mul ε.hom), biprod.inl_desc, biprod.inr_desc,
      IsBosonSum.tensorHom_one_comp_mul]
  · rw [reassoc_of% (BosonAlgebra.inr_inr_mul ε.hom), biprod.inl_desc, biprod.inr_desc, hf]

/-- **The universal property**: a morphism `f` from a boson to an algebra `B` whose square is the
unit of `B` extends to one and only one map of algebras `𝟙 ⊕ X ⟶ B`. -/
theorem existsUnique_bosonAlgebra_hom (B : Mon C) (f : X ⟶ B.X)
    (hf : (f ⊗ₘ f) ≫ μ[B.X] = ε.hom ≫ η[B.X]) :
    ∃! φ : (bosonAlgebra X ε h).toMon ⟶ B, (biprod.inr : X ⟶ 𝟙_ C ⊞ X) ≫ φ.hom = f :=
  ⟨Mon.Hom.mk' (M := (bosonAlgebra X ε h).toMon) (biprod.desc η[B.X] f) (biprod.inl_desc _ _)
    (BosonAlgebra.mul_desc ε hf), biprod.inr_desc _ _, fun ψ hψ => Mon.Hom.ext <|
      biprod.hom_ext' _ _ ((IsMonHom.one_hom ψ.hom).trans (biprod.inl_desc _ _).symm)
        (hψ.trans (biprod.inr_desc _ _).symm)⟩

/-- Let a commutative algebra be the sum of its unit and an object `X` whose square is the unit
along an isomorphism `ε : X ⊗ X ≅ 𝟙`.  Then the braiding of `X` with itself is the identity, and
the algebra is isomorphic to `𝟙 ⊕ X`. -/
theorem nonempty_bosonAlgebra_iso {A : C} [MonObj A] [IsCommMonObj A] {r : X ⟶ A} {p : A ⟶ 𝟙_ C}
    {q : A ⟶ X} (hA : IsBosonSum A r p q ε) :
    ∃ h : (β_ X X).hom = 𝟙 (X ⊗ X), Nonempty (bosonAlgebra X ε h ≅ CommMon.mk A) := by
  have h : (β_ X X).hom = 𝟙 (X ⊗ X) := by
    have h1 := congrArg ((r ⊗ₘ r) ≫ · ≫ p) (IsCommMonObj.mul_comm A)
    simp only [BraidedCategory.braiding_naturality_assoc, Category.assoc, reassoc_of% hA.mul,
      hA.one_comp_p, Category.comp_id] at h1
    rwa [← cancel_mono ε.hom, Category.id_comp]
  let e : 𝟙_ C ⊞ X ≅ A :=
    { hom := biprod.desc η[A] r
      inv := biprod.lift p q
      hom_inv_id := biprod.hom_ext' _ _
        (biprod.hom_ext _ _ (by simp [hA.one_comp_p]) (by simp [hA.one_comp_q]))
        (biprod.hom_ext _ _ (by simp [hA.r_comp_p]) (by simp [hA.r_comp_q]))
      inv_hom_id := by rw [biprod.lift_desc, hA.total] }
  exact ⟨h, ⟨CommMon.mkIso (M := bosonAlgebra X ε h) (N := CommMon.mk A) e (biprod.inl_desc _ _)
    (BosonAlgebra.mul_desc ε hA.mul)⟩⟩

/-- The algebra of a boson is the sum of its unit and the boson, whose square is the unit. -/
theorem isBosonSum_bosonAlgebra :
    IsBosonSum (bosonAlgebra X ε h).X (biprod.inr : X ⟶ 𝟙_ C ⊞ X) (biprod.fst : 𝟙_ C ⊞ X ⟶ 𝟙_ C)
      (biprod.snd : 𝟙_ C ⊞ X ⟶ X) ε :=
  ⟨biprod.inl_fst, biprod.inr_snd, biprod.inl_snd, biprod.inr_fst, biprod.total,
    BosonAlgebra.inr_inr_mul ε.hom⟩

/-- In a linear category, two isomorphisms `X ⊗ X ≅ 𝟙` that differ by the square of an invertible
scalar define isomorphic algebras. -/
theorem nonempty_bosonAlgebra_iso_of_eq_smul {k : Type w} [Field k] [Linear k C]
    [MonoidalLinear k C] {ε' : X ⊗ X ≅ 𝟙_ C} {c : k} (hc : c ≠ 0)
    (hε : ε'.hom = (c * c) • ε.hom) :
    Nonempty (bosonAlgebra X ε' h ≅ bosonAlgebra X ε h) := by
  have key : ∀ {A : C} [MonObj A] {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X},
      IsBosonSum A r p q ε → IsBosonSum A (c • r) p (c⁻¹ • q) ε' := fun hA =>
    { one_comp_p := hA.one_comp_p
      r_comp_q := by simp [hA.r_comp_q, smul_smul, hc]
      one_comp_q := by simp [hA.one_comp_q]
      r_comp_p := by simp [hA.r_comp_p]
      total := by simp [hA.total, smul_smul, hc]
      mul := by
        rw [hε, Linear.smul_comp, ← hA.mul, MonoidalCategory.tensorHom_def,
          MonoidalCategory.tensorHom_def]
        simp [smul_smul] }
  exact (nonempty_bosonAlgebra_iso ε' (A := (bosonAlgebra X ε h).X)
    (key (isBosonSum_bosonAlgebra ε h))).2

/-- Over an algebraically closed field, where the endomorphisms of `𝟙` are scalars, the algebra does
not depend on the isomorphism `X ⊗ X ≅ 𝟙`. -/
theorem nonempty_bosonAlgebra_iso_of_isAlgClosed (k : Type w) [Field k] [IsAlgClosed k]
    [Linear k C] [MonoidalLinear k C] (hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C))
    (ε' : X ⊗ X ≅ 𝟙_ C) : Nonempty (bosonAlgebra X ε' h ≅ bosonAlgebra X ε h) := by
  obtain ⟨c, hc⟩ := hU (ε.inv ≫ ε'.hom)
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
  have h1 : ε'.hom = (d * d) • ε.hom := by
    rw [← Category.comp_id ε.hom, ← Linear.comp_smul, ← hc, Iso.hom_inv_id_assoc]
  by_cases hd : d = 0
  · have h2 : 𝟙 (𝟙_ C) = 0 := by
      rw [← ε'.inv_hom_id, h1, hd, mul_zero, zero_smul, comp_zero]
    have h3 : ∀ f : X ⊗ X ⟶ 𝟙_ C, f = 0 := fun f => by rw [← Category.comp_id f, h2, comp_zero]
    exact nonempty_bosonAlgebra_iso_of_eq_smul ε h (one_ne_zero (α := k))
      ((h3 _).trans (h3 _).symm)
  · exact nonempty_bosonAlgebra_iso_of_eq_smul ε h hd h1

omit [HasBinaryBiproducts C] [BraidedCategory C] in
/-- The endomorphisms of an algebra that is the sum of its unit and a boson `X` with only scalar
endomorphisms and no morphism to `𝟙`. -/
theorem exists_involution_of_isBosonSum {A : Mon C} {r : X ⟶ A.X} {p : A.X ⟶ 𝟙_ C} {q : A.X ⟶ X}
    (hA : IsBosonSum A.X r p q ε) {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
    (h2 : (2 : k) ≠ 0) (h1 : 𝟙 (𝟙_ C) ≠ 0) (hX : ∀ f : X ⟶ 𝟙_ C, f = 0)
    (hS : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    ∃ s : A ⟶ A, s ≠ 𝟙 _ ∧ s ≫ s = 𝟙 _ ∧ ∀ t : A ⟶ A, t = 𝟙 _ ∨ t = s := by
  have hu : ∀ t t' : A ⟶ A, r ≫ t.hom = r ≫ t'.hom → t = t' := fun t t' ht => Mon.Hom.ext <| by
    rw [← Category.id_comp t.hom, ← Category.id_comp t'.hom, ← hA.total]
    simp only [Preadditive.add_comp, Category.assoc, IsMonHom.one_hom, ht]
  have h1s : η[A.X] ≫ (p ≫ η[A.X] - q ≫ r) = η[A.X] := by
    rw [Preadditive.comp_sub, reassoc_of% hA.one_comp_p, reassoc_of% hA.one_comp_q, zero_comp,
      sub_zero]
  have hrs : r ≫ (p ≫ η[A.X] - q ≫ r) = -r := by
    rw [Preadditive.comp_sub, reassoc_of% hA.r_comp_p, reassoc_of% hA.r_comp_q, zero_comp,
      zero_sub]
  have hμr := IsBosonSum.one_tensorHom_comp_mul (A := A.X) r
  have hrμ := IsBosonSum.tensorHom_one_comp_mul (A := A.X) r
  have hneg : ∀ {Y Z : C} (f : Y ⟶ A.X) (g : Z ⟶ A.X), f ⊗ₘ (-g) = -(f ⊗ₘ g) := fun f g => by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      show A.X ◁ (-g) = -(A.X ◁ g) from (tensorLeft A.X).map_neg, Preadditive.comp_neg]
  have hneg' : ∀ {Y Z : C} (f : Y ⟶ A.X) (g : Z ⟶ A.X), (-f) ⊗ₘ g = -(f ⊗ₘ g) := fun f g => by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      show (-f) ▷ _ = -(f ▷ _) from (tensorRight _).map_neg, Preadditive.neg_comp]
  let s : A ⟶ A := Mon.Hom.mk' (p ≫ η[A.X] - q ≫ r) h1s (by
    refine hA.hom_ext ?_ ?_ ?_ ?_ <;> rw [tensorHom_comp_tensorHom_assoc]
    · rw [h1s, reassoc_of% (IsBosonSum.one_tensorHom_one_comp_mul A.X), h1s,
        IsBosonSum.one_tensorHom_one_comp_mul]
    · rw [h1s, hrs, reassoc_of% hμr, hrs, hneg, Preadditive.neg_comp, hμr, Preadditive.comp_neg]
    · rw [h1s, hrs, reassoc_of% hrμ, hrs, hneg', Preadditive.neg_comp, hrμ, Preadditive.comp_neg]
    · rw [hrs, reassoc_of% hA.mul, h1s, hneg, hneg', neg_neg, hA.mul])
  have hr0 : r ≠ 0 := fun hr => h1 <| by
    rw [← ε.inv_hom_id, ← Category.id_comp ε.hom, ← id_tensorHom_id, ← hA.r_comp_q, hr, zero_comp,
      MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_comp,
      comp_zero]
  refine ⟨s, fun hs => hr0 ?_, hu _ _ ?_, fun t => ?_⟩
  · have h3 : -r = r := hrs.symm.trans ((congrArg (r ≫ Mon.Hom.hom ·) hs).trans
      (Category.comp_id _))
    have h4 : (2 : k) • r = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h3]
      exact neg_add_cancel r
    exact (smul_eq_zero.1 h4).resolve_left h2
  · change r ≫ (p ≫ η[A.X] - q ≫ r) ≫ (p ≫ η[A.X] - q ≫ r) = r ≫ 𝟙 _
    rw [reassoc_of% hrs, Preadditive.neg_comp, hrs, neg_neg, Category.comp_id]
  · obtain ⟨c, hc⟩ := hS ((r ≫ t.hom) ≫ q)
    have h3 : r ≫ t.hom = c • r := by
      rw [← Category.comp_id (r ≫ t.hom), ← hA.total, Preadditive.comp_add, ← Category.assoc _ p,
        ← Category.assoc _ q, hX ((r ≫ t.hom) ≫ p), hc, zero_comp, zero_add, Linear.smul_comp,
        Category.id_comp]
    have h4 : (c * c - 1) • 𝟙 (𝟙_ C) = 0 := by
      have h5 : (r ⊗ₘ r) ≫ μ[A.X] ≫ t.hom = (r ⊗ₘ r) ≫ (t.hom ⊗ₘ t.hom) ≫ μ[A.X] :=
        congrArg _ (IsMonHom.mul_hom t.hom)
      have h6 : (c • r) ⊗ₘ (c • r) = (c * c) • (r ⊗ₘ r) := by
        simp [MonoidalCategory.tensorHom_def, smul_smul]
      rw [reassoc_of% hA.mul, IsMonHom.one_hom, tensorHom_comp_tensorHom_assoc, h3, h6,
        Linear.smul_comp, hA.mul, ← Linear.comp_smul, cancel_epi] at h5
      rw [sub_smul, one_smul, sub_eq_zero, ← hA.one_comp_p, ← Linear.smul_comp, ← h5]
    rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h1)) with
      rfl | rfl
    · exact Or.inl (hu _ _ (h3.trans ((one_smul k r).trans (Category.comp_id r).symm)))
    · exact Or.inr (hu _ _ (h3.trans ((neg_one_smul k r).trans hrs.symm)))

/-- If the boson has only scalar endomorphisms and no morphism to `𝟙`, its algebra has exactly one
endomorphism besides the identity, which is of order two: the group of automorphisms is `ℤ/2`. -/
theorem exists_bosonAlgebra_involution (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    (h2 : (2 : k) ≠ 0) (h1 : 𝟙 (𝟙_ C) ≠ 0) (hX : ∀ f : X ⟶ 𝟙_ C, f = 0)
    (hS : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    ∃ s : (bosonAlgebra X ε h).toMon ⟶ (bosonAlgebra X ε h).toMon, s ≠ 𝟙 _ ∧ s ≫ s = 𝟙 _ ∧
      ∀ t : (bosonAlgebra X ε h).toMon ⟶ (bosonAlgebra X ε h).toMon, t = 𝟙 _ ∨ t = s :=
  exists_involution_of_isBosonSum ε (isBosonSum_bosonAlgebra ε h) h2 h1 hX hS

/-- If `2` is invertible, the endomorphisms of `𝟙` are scalars and the boson is not the unit object,
the algebra is étale and connected. -/
theorem isCondensable_bosonAlgebra [HasFiniteBiproducts C] (k : Type w) [Field k] [Linear k C]
    [MonoidalLinear k C] (h2 : (2 : k) ≠ 0) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C)) (hX : ∀ f : 𝟙_ C ⟶ X, f = 0) :
    IsCondensable k (bosonAlgebra X ε h).X := by
  obtain ⟨A, _, _, hA, b, e, ⟨hb⟩, hη, hμ⟩ :=
    exists_isCondensable_of_boson k h2 X ε h hU h1 hX
  have hη' : η[A] = b.inl ≫ e.inv := by rw [← hη, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hB : IsBosonSum A (b.inr ≫ e.inv) (e.hom ≫ b.fst) (e.hom ≫ b.snd) ε :=
    { one_comp_p := by rw [reassoc_of% hη, b.inl_fst]
      r_comp_q := by rw [Category.assoc, e.inv_hom_id_assoc, b.inr_snd]
      one_comp_q := by rw [reassoc_of% hη, b.inl_snd]
      r_comp_p := by rw [Category.assoc, e.inv_hom_id_assoc, b.inr_fst]
      total := by
        rw [hη', Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc b.fst,
          ← Category.assoc b.snd, ← Preadditive.add_comp, IsBilimit.binary_total hb,
          Category.id_comp, e.hom_inv_id]
      mul := hμ }
  obtain ⟨_, ⟨j⟩⟩ := nonempty_bosonAlgebra_iso ε hB
  let i : A ≅ (bosonAlgebra X ε h).X := (CommMon.forget C).mapIso j.symm
  have : IsMonHom i.hom := j.inv.hom.isMonHom_hom
  exact ⟨inferInstance, FullCentre.isSeparableAlgebra_of_iso i hA.2.1,
    (Linear.homCongr k (Iso.refl _) i).finrank_eq.symm.trans hA.2.2⟩

end General

section Toric

open ToricRep TensorProduct

instance : HasBinaryBiproducts ChargeFluxRep :=
  inferInstanceAs (HasBinaryBiproducts (Rep.{0} ℂ (ℤˣ × ℤˣ)))

/-- The product of two signs is trivial. -/
theorem trivial_mul_eq (g : ℤˣ × ℤˣ) (x y : ℂ) :
    Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ g (x * y) =
      scalarRep chi₁ ℂ g x * scalarRep chi₁ ℂ g y := by
  rcases Int.units_eq_one_or g.1 with h | h <;> simp [scalarRep_apply, chi₁_apply, h]

/-- The multiplication `ℂ ⊗ ℂ ≅ ℂ`, as an isomorphism from the square of the electric line `e` of
the toric code to the unit object. -/
noncomputable def electricSquare : ChargeFluxRep.e ⊗ ChargeFluxRep.e ≅ 𝟙_ ChargeFluxRep :=
  Rep.mkIso (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := (scalarRep chi₁ ℂ).tprod (scalarRep chi₁ ℂ))
    (σ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ) <| .mk (TensorProduct.lid ℂ ℂ) fun g =>
      (repMul _ _ _ trivial_mul_eq).hom.isIntertwining' g

/-- The electric line of the toric code is a boson: its braiding with itself is the identity. -/
theorem braiding_electric : (β_ ChargeFluxRep.e ChargeFluxRep.e).hom = 𝟙 _ := by
  rw [← cancel_mono electricSquare.hom, Category.id_comp]
  exact (congrArg (· ≫ electricSquare.hom) (braiding_hom_of_flux_eq_id e flux_e)).trans
    (braiding_comp_repMul _ _ _ trivial_mul_eq trivial_mul_eq)

/-- The function `c ↦ (c, -c)` on two points. -/
noncomputable def electricIncl : ChargeFluxRep.e ⟶ ChargeFluxRep.chargeAlg :=
  Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := scalarRep chi₁ ℂ) (σ := chargeRep)
    ⟨LinearMap.prod LinearMap.id (-LinearMap.id), fun g => by
      ext
      all_goals
        rcases Int.units_eq_one_or g.1 with h | h <;>
          simp [scalarRep_apply, chi₁_apply, chargeRep_apply, h]⟩

/-- The mean `(a, b) ↦ (a + b) / 2` of a function on two points. -/
noncomputable def mean : ChargeFluxRep.chargeAlg ⟶ 𝟙_ ChargeFluxRep :=
  Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := chargeRep) (σ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ)
    ⟨(2⁻¹ : ℂ) • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ), fun g => by
      ext
      all_goals rcases Int.units_eq_one_or g.1 with h | h <;> simp [chargeRep_apply, h]⟩

/-- Half the difference `(a, b) ↦ (a - b) / 2` of a function on two points. -/
noncomputable def halfDifference : ChargeFluxRep.chargeAlg ⟶ ChargeFluxRep.e :=
  Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := chargeRep) (σ := scalarRep chi₁ ℂ)
    ⟨(2⁻¹ : ℂ) • (LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ), fun g => by
      ext
      all_goals
        rcases Int.units_eq_one_or g.1 with h | h <;>
          simp [scalarRep_apply, chi₁_apply, chargeRep_apply, h]⟩

/-- Maps of representations that agree as linear maps are equal. -/
theorem rep_hom_ext {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (ℤˣ × ℤˣ) V} {σ : Representation ℂ (ℤˣ × ℤˣ) W}
    {f g : Rep.of ρ ⟶ Rep.of σ} (h : f.hom.toLinearMap = g.hom.toLinearMap) : f = g :=
  Rep.hom_ext (Representation.IntertwiningMap.ext h)

/-- The functions on two points are the sum of the constants and of the functions `(c, -c)`, whose
products are constant. -/
theorem isBosonSum_chargeAlg :
    IsBosonSum ChargeFluxRep.chargeAlg electricIncl mean halfDifference electricSquare where
  one_comp_p := rep_hom_ext (ρ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ)
    (σ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ) <| LinearMap.ext_ring <| by
      change (2⁻¹ : ℂ) • ((1 : ℂ) + 1) = 1
      norm_num
  r_comp_q := rep_hom_ext (ρ := scalarRep chi₁ ℂ) (σ := scalarRep chi₁ ℂ) <|
    LinearMap.ext_ring <| by
      change (2⁻¹ : ℂ) • ((1 : ℂ) - -1) = 1
      norm_num
  one_comp_q := rep_hom_ext (ρ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ) (σ := scalarRep chi₁ ℂ) <|
    LinearMap.ext_ring <| by
      change (2⁻¹ : ℂ) • ((1 : ℂ) - 1) = 0
      norm_num
  r_comp_p := rep_hom_ext (ρ := scalarRep chi₁ ℂ) (σ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ) <|
    LinearMap.ext_ring <| by
      change (2⁻¹ : ℂ) • ((1 : ℂ) + -1) = 0
      norm_num
  total := rep_hom_ext (ρ := chargeRep) (σ := chargeRep) <| LinearMap.ext fun x => by
    change algebraMap ℂ (ℂ × ℂ) ((2⁻¹ : ℂ) • (x.1 + x.2)) +
      ((2⁻¹ : ℂ) • (x.1 - x.2), -((2⁻¹ : ℂ) • (x.1 - x.2))) = x
    ext <;> simp <;> ring
  mul := rep_hom_ext (ρ := (scalarRep chi₁ ℂ).tprod (scalarRep chi₁ ℂ)) (σ := chargeRep) <|
    TensorProduct.ext' fun x y => by
      change ((x, -x) : ℂ × ℂ) * (y, -y) = algebraMap ℂ (ℂ × ℂ) (x • y)
      ext <;> simp

/-- In the toric code the algebra `𝟙 ⊕ e` of the electric line is the algebra of functions on two
points that the charge exchanges: the regular algebra of the subcategory `Rep(ℤ/2)` that `e`
generates. -/
theorem nonempty_bosonAlgebra_electric_iso :
    Nonempty (bosonAlgebra ChargeFluxRep.e electricSquare braiding_electric ≅
      CommMon.mk ChargeFluxRep.chargeAlg) :=
  (nonempty_bosonAlgebra_iso electricSquare isBosonSum_chargeAlg).2

/-- The fermion `e ⊗ m` of the toric code is not a boson: its braiding with itself is not the
identity. -/
theorem braiding_fermion_ne :
    (β_ (ChargeFluxRep.e ⊗ ChargeFluxRep.m) (ChargeFluxRep.e ⊗ ChargeFluxRep.m)).hom ≠ 𝟙 _ := by
  have key : ∀ g : ℤˣ × ℤˣ, chi₁ g * chi₂ g = -1 → actHom g (e ⊗ m) = -𝟙 _ := fun g hg =>
    applyAsHom_eq_neg_id (Rep.of ((scalarRep chi₁ ℂ).tprod (scalarRep chi₂ ℂ))) g <|
      LinearMap.congr_fun (f := TensorProduct.map (scalarRep chi₁ ℂ g) (scalarRep chi₂ ℂ g))
        (g := -LinearMap.id) <| TensorProduct.ext' fun x y => by
          change (chi₁ g • x) ⊗ₜ[ℂ] (chi₂ g • y) = -(x ⊗ₜ[ℂ] y)
          rw [TensorProduct.smul_tmul_smul, hg, neg_one_smul]
  intro h
  have h1 : (β_ (e ⊗ m) (e ⊗ m)).hom = 𝟙 _ := h
  rw [braiding_hom_of_flux_eq_neg_id _ (key (1, -1) (by simp [chi₁_apply, chi₂_apply])),
    show charge (e ⊗ m) = -𝟙 _ from key (-1, 1) (by simp [chi₁_apply, chi₂_apply])] at h1
  let V := Rep.of ((scalarRep chi₁ ℂ).tprod (scalarRep chi₂ ℂ))
  let v : ℂ ⊗[ℂ] ℂ := 1 ⊗ₜ 1
  have h2 : v ⊗ₜ[ℂ] (-v) = v ⊗ₜ[ℂ] v :=
    congrArg (fun f : V ⊗ V ⟶ V ⊗ V => f.hom (v ⊗ₜ[ℂ] v)) h1
  have h3 := congrArg (fun t => TensorProduct.lid ℂ ℂ (TensorProduct.map
    (TensorProduct.lid ℂ ℂ).toLinearMap (TensorProduct.lid ℂ ℂ).toLinearMap t)) h2
  norm_num [v] at h3

/-- No commutative algebra of the toric code is the algebra of the fermion `e ⊗ m`. -/
theorem not_nonempty_bosonAlgebra_fermion_iso (A : CommMon ChargeFluxRep)
    (ε : (ChargeFluxRep.e ⊗ ChargeFluxRep.m) ⊗ (ChargeFluxRep.e ⊗ ChargeFluxRep.m) ≅ 𝟙_ _) :
    ¬ ∃ h, Nonempty (bosonAlgebra (ChargeFluxRep.e ⊗ ChargeFluxRep.m) ε h ≅ A) :=
  fun h => braiding_fermion_ne h.1

end Toric

end Published5

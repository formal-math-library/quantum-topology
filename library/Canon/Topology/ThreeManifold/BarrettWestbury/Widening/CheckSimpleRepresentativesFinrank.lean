import Canon.Topology.ThreeManifold.BarrettWestbury


noncomputable section

open CategoryTheory MonoidalCategory Limits
universe v u

namespace CategoryTheory.PivotalCategory.BarrettWestburyCheck

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type v) [Field k] [Linear k C]

theorem id_ne_zero_of_finrank_eq_one {X : C} (h : Module.finrank k (X ⟶ X) = 1) : 𝟙 X ≠ 0 := by
  intro h0
  have : Subsingleton (X ⟶ X) := ⟨fun f g => by
    rw [← Category.comp_id f, ← Category.comp_id g, h0, Limits.comp_zero, Limits.comp_zero]⟩
  rw [Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

open scoped Classical in
theorem compSum_lof_tmul {J : Set C} {X Y : C} (a : J) (f : X ⟶ a.1) (g : a.1 ⟶ Y) :
    compSum k J X Y (DirectSum.lof k J (fun b : J => TensorProduct k (X ⟶ b.1) (b.1 ⟶ Y)) a
      (TensorProduct.tmul k f g)) = f ≫ g := by
  rw [compSum, DirectSum.toModule_lof, TensorProduct.lift.tmul, Linear.comp_apply]
  rfl

theorem nonempty_iso_of_comp_eq_smul {X A : C} (hX : 𝟙 X ≠ 0) (hA0 : 𝟙 A ≠ 0)
    (hA : Module.finrank k (A ⟶ A) = 1) (f : X ⟶ A) (g : A ⟶ X) (c : k) (hc : c ≠ 0)
    (hfg : f ≫ g = c • 𝟙 X) : Nonempty (X ≅ A) := by
  obtain ⟨d, hd'⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 A) hA0).1 hA (g ≫ f)
  have h2 : (c * c) • 𝟙 X = (d * c) • 𝟙 X := by
    calc (c * c) • 𝟙 X = (f ≫ g) ≫ (f ≫ g) := by
          rw [hfg, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      _ = f ≫ (g ≫ f) ≫ g := by simp only [Category.assoc]
      _ = (d * c) • 𝟙 X := by
          rw [← hd', Linear.smul_comp, Linear.comp_smul, Category.id_comp, hfg, smul_smul]
  have h0 : (c * c - d * c) • 𝟙 X = 0 := by rw [sub_smul]; exact sub_eq_zero.2 h2
  have hcd : c * c = d * c := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hX)
  have hd : g ≫ f = c • 𝟙 A := by rw [← hd', mul_right_cancel₀ hc hcd]
  exact ⟨{ hom := f
           inv := c⁻¹ • g
           hom_inv_id := by rw [Linear.comp_smul, hfg, smul_smul, inv_mul_cancel₀ hc, one_smul]
           inv_hom_id := by rw [Linear.smul_comp, hd, smul_smul, inv_mul_cancel₀ hc, one_smul] }⟩

variable [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsNondegenerateSpherical C k] (J : Set C)

open scoped Classical in
theorem finrank_end_eq_one_of_mem (hJ : IsSimpleRepresentatives k J) {a : C} (ha : a ∈ J) :
    Module.finrank k (a ⟶ a) = 1 := by
  have : ∀ X Y : C, FiniteDimensional k (X ⟶ Y) :=
    IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k)
  have hne : 𝟙 a ≠ 0 := fun h => hJ.1 a ha ((IsZero.iff_id_eq_zero a).2 h)
  let g := compSum k J a a ∘ₗ
    DirectSum.lof k J (fun b : J => TensorProduct k (a ⟶ b.1) (b.1 ⟶ a)) ⟨a, ha⟩
  have hg : Function.Injective g := by
    rw [LinearMap.coe_comp]
    refine (hJ.2.2 a a).1.comp fun x y h => ?_
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at h
    exact DirectSum.of_injective (β := fun b : J => TensorProduct k (a ⟶ b.1) (b.1 ⟶ a)) _ h
  have hle := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_tensorProduct] at hle
  have hpos : 0 < Module.finrank k (a ⟶ a) :=
    (Module.finrank_pos_iff_of_free k (a ⟶ a)).2 (nontrivial_of_ne _ _ hne)
  nlinarith

open scoped Classical in
theorem lemma211_finrank (hJ : IsSimpleRepresentatives k J) :
    (∀ a ∈ J, Module.finrank k (a ⟶ a) = 1) ∧ ∀ x, Module.finrank k (x ⟶ x) = 1 →
      ∃! a, a ∈ J ∧ Nonempty (x ≅ a) := by
  refine ⟨fun a ha => finrank_end_eq_one_of_mem k J hJ ha, fun x hx => ?_⟩
  have hx0 := id_ne_zero_of_finrank_eq_one k hx
  refine existsUnique_of_exists_of_unique ?_ fun a b ⟨haJ, ⟨ea⟩⟩ ⟨hbJ, ⟨eb⟩⟩ => ?_
  · by_contra hno
    have hzero : ∀ (a : J) (f : x ⟶ a.1) (g : a.1 ⟶ x), f ≫ g = 0 := fun a f g => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 x) hx0).1 hx (f ≫ g)
      by_cases hc0 : c = 0
      · rw [← hc, hc0, zero_smul]
      · have hA0 : 𝟙 a.1 ≠ 0 := fun h => hJ.1 a.1 a.2 ((IsZero.iff_id_eq_zero a.1).2 h)
        exact (hno ⟨a.1, a.2, nonempty_iso_of_comp_eq_smul k hx0 hA0
          (finrank_end_eq_one_of_mem k J hJ a.2) f g c hc0 hc.symm⟩).elim
    have h0 : compSum k J x x = 0 := by
      refine DirectSum.linearMap_ext k fun a => TensorProduct.ext' fun f g => ?_
      rw [LinearMap.comp_apply, compSum_lof_tmul, hzero, LinearMap.zero_comp,
        LinearMap.zero_apply]
    obtain ⟨y, hy⟩ := (hJ.2.2 x x).2 (𝟙 x)
    rw [h0, LinearMap.zero_apply] at hy
    exact hx0 hy.symm
  · by_contra hab
    exact (hJ.2.1 haJ hbJ hab).false (ea.symm ≪≫ eb)

end CategoryTheory.PivotalCategory.BarrettWestburyCheck

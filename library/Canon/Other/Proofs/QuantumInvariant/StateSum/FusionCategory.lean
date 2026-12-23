import Canon.Other.Proofs.Lemmas.Category.Center.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron

/-!
# Spherical fusion categories are finite semisimple spherical categories

When the simple objects of a pivotal fusion category have scalar endomorphisms, as over an
algebraically closed field, its trace pairing has no kernel,
and a finite splitting family is a complete family of simple objects; so the state sum of Barrett
and Westbury applies to spherical fusion categories.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v u i

variable (k : Type w) [Field k]

/-- A finite splitting family is a complete family of simple objects. -/
theorem IsSplittingFamily.isCompleteSimpleFamily {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {ι : Type i} [Fintype ι] [DecidableEq ι] {s : ι → C}
    (hs : IsSplittingFamily k s) : IsCompleteSimpleFamily k s where
  id_ne_zero := hs.id_ne_zero
  not_iso a b hab :=
    ⟨fun e => hs.id_ne_zero a (by rw [← e.hom_inv_id, hs.eq_zero a b hab e.hom, Limits.zero_comp])⟩
  composition_bijective X Y := by
    obtain ⟨π, ι', htot, -⟩ :=
      hs.exists_total Y Finset.univ fun a ha => absurd (Finset.mem_univ a) ha
    set F := DirectSum.toModule k ι (X ⟶ Y) fun a =>
      TensorProduct.lift (Linear.comp X (s a) Y : (X ⟶ s a) →ₗ[k] (s a ⟶ Y) →ₗ[k] (X ⟶ Y))
    let G : (X ⟶ Y) →ₗ[k] DirectSum ι fun a => (X ⟶ s a) ⊗[k] (s a ⟶ Y) :=
      ∑ p, (DirectSum.lof k ι (fun a => (X ⟶ s a) ⊗[k] (s a ⟶ Y)) p.1.1).comp
        (((TensorProduct.mk k (X ⟶ s p.1.1) (s p.1.1 ⟶ Y)).flip (ι' p)).comp
          (Linear.rightComp k X (π p)))
    have hFG : ∀ f, F (G f) = f := fun f => by
      simp only [G, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, F]
      erw [Finset.sum_congr rfl fun p _ => DirectSum.toModule_lof k _ _]
      simp only [LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.lift.tmul,
        Linear.rightComp_apply]
      calc ∑ p, (f ≫ π p) ≫ ι' p = f ≫ ∑ p, π p ≫ ι' p := by simp [Preadditive.comp_sum]
        _ = f := by rw [htot, Category.comp_id]
    have hGF : G.comp F = LinearMap.id := by
      refine DirectSum.linearMap_ext k fun a => TensorProduct.ext' fun u w => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, F, DirectSum.toModule_lof,
        TensorProduct.lift.tmul, G, LinearMap.sum_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, Linear.rightComp_apply]
      change ∑ p : Σ b : (Finset.univ : Finset ι), Fin (Module.finrank k (s b ⟶ Y)),
        DirectSum.lof k ι (fun b => (X ⟶ s b) ⊗[k] (s b ⟶ Y)) p.1.1
          (((u ≫ w) ≫ π p) ⊗ₜ ι' p) = DirectSum.lof k ι _ a (u ⊗ₜ w)
      have ha : a ∈ (Finset.univ : Finset ι) := Finset.mem_univ a
      have key : ∀ p : Σ b : (Finset.univ : Finset ι), Fin (Module.finrank k (s b ⟶ Y)),
          p.1.1 ≠ a → w ≫ π p = 0 := fun p hp => hs.eq_zero a p.1.1 (Ne.symm hp) _
      have hcoef : ∀ q : Fin (Module.finrank k (s a ⟶ Y)), ∃ c : k,
          w ≫ π ⟨⟨a, ha⟩, q⟩ = c • 𝟙 (s a) := fun q => hs.exists_smul a _
      choose c hc using hcoef
      have hw : w = ∑ q, c q • ι' ⟨⟨a, ha⟩, q⟩ := by
        calc w = w ≫ ∑ p, π p ≫ ι' p := by rw [htot, Category.comp_id]
          _ = ∑ p, (w ≫ π p) ≫ ι' p := by simp [Preadditive.comp_sum]
          _ = ∑ q, (w ≫ π ⟨⟨a, ha⟩, q⟩) ≫ ι' ⟨⟨a, ha⟩, q⟩ := by
            rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨a, ha⟩]
            · intro b _ hb
              exact Finset.sum_eq_zero fun q _ => by
                rw [key ⟨b, q⟩ fun e => hb (Subtype.ext e), Limits.zero_comp]
            · exact fun h => absurd (Finset.mem_univ _) h
          _ = _ := Finset.sum_congr rfl fun q _ => by
            rw [hc q, Linear.smul_comp, Category.id_comp]
      rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨a, ha⟩]
      · conv_rhs => rw [hw, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Category.assoc, hc q, Linear.comp_smul, Category.comp_id, TensorProduct.smul_tmul]
      · intro b _ hb
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [Category.assoc, key ⟨b, q⟩ fun e => hb (Subtype.ext e), Limits.comp_zero,
          TensorProduct.zero_tmul, map_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    exact ⟨Function.LeftInverse.injective fun z => LinearMap.congr_fun hGF z,
      Function.RightInverse.surjective hFG⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFusionCategory k C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

include k in
/-- In a pivotal fusion category a morphism all whose composites have trace zero vanishes. -/
theorem isNondegenerateSpherical_of_isFusionCategory : IsNondegenerateSpherical C := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory (k := k)
  have := simple_unit k (C := C)
  intro X Y f hf
  refine (isSplittingFamily_simpleRep k).eq_zero_of_forall_comp_eq_zero f fun s u => ?_
  by_contra h
  have := epi_of_nonzero_to_simple h
  obtain ⟨v, hv⟩ := exists_section_of_simple (f ≫ u)
  have htr : catTrace (𝟙 s.rep) = 0 := by
    rw [← hv, catTrace_comp_comm, Category.assoc, catTrace_comp_comm]
    exact hf (u ≫ v)
  exact qdim_ne_zero (k := k) s.rep (id_nonzero _)
    (by rw [qdim, ← catTrace_id, htr, endScalar_eq_iff, zero_smul])

omit [PivotalCategory C] in
/-- Representatives of the simple classes form a complete family. -/
theorem isCompleteSimpleFamily_rep [DecidableEq (SimpleClass C)] [Fintype (SimpleClass C)] :
    IsCompleteSimpleFamily k fun s : SimpleClass C => s.rep :=
  (isSplittingFamily_simpleRep k).isCompleteSimpleFamily k

/-- A spherical fusion category whose simple objects have scalar endomorphisms is a finite
semisimple spherical category. -/
theorem isFiniteSemisimpleSpherical_of_isFusionCategory [IsSpherical C] :
    IsFiniteSemisimpleSpherical k C where
  finiteDimensional X Y := IsMultifusionCategory.finiteDimensional_hom X Y
  unit_bijective := HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)
  nondegenerate := isNondegenerateSpherical_of_isFusionCategory k
  exists_completeSimpleFamily := by
    have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
    have := Fintype.ofFinite (SimpleClass C)
    have h := isSplittingFamily_simpleRep k (C := C)
    let e := Fintype.equivFin (SimpleClass C)
    have h' : IsSplittingFamily k fun i => (e.symm i).rep :=
      { eq_zero := fun i j hij => h.eq_zero _ _ (e.symm.injective.ne hij)
        exists_smul := fun i => h.exists_smul _
        id_ne_zero := fun i => h.id_ne_zero _
        id_mem_span := fun X => by
          refine Submodule.span_mono ?_ (h.id_mem_span X)
          rintro f ⟨t, u, v, hf⟩
          obtain ⟨i, rfl⟩ := e.symm.surjective t
          exact ⟨i, u, v, hf⟩ }
    exact ⟨_, _, h'.isCompleteSimpleFamily k⟩

end Canon

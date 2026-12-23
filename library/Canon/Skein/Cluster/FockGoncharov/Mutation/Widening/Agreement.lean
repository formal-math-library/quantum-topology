import Canon.Skein.Cluster.FockGoncharov.Mutation


noncomputable section

namespace ClusterEnsemble.LatticeSeed

open AlgebraicGeometry CategoryTheory

variable {I : Type*} [Fintype I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)
  {K : Type} [CommRing K]

theorem latticeTorus_points_bijective (L : Type) [AddCommGroup L] :
    Function.Bijective fun x : L →+ Additive Kˣ =>
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K L
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft x))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ torusScheme ℤ L) := by
  refine ⟨fun x y h => ?_, fun p => ?_⟩
  · have h' := congrArg (fun q => (Spec.preimage q).hom) h
    simp only [Spec.preimage_map, CommRingCat.hom_ofHom] at h'
    ext v
    have hv := congrArg (fun φ : AddMonoidAlgebra ℤ L →+* K => φ (AddMonoidAlgebra.single v 1)) h'
    simpa using hv
  · refine ⟨AddMonoidHom.toMultiplicativeLeft.symm (MonoidHom.toHomUnits
      ((AddMonoidAlgebra.lift ℤ K L).symm (Spec.preimage p).hom.toIntAlgHom)), ?_⟩
    have h : (AddMonoidAlgebra.lift ℤ K L ((Units.coeHom K).comp
        (AddMonoidHom.toMultiplicativeLeft (AddMonoidHom.toMultiplicativeLeft.symm
          (MonoidHom.toHomUnits ((AddMonoidAlgebra.lift ℤ K L).symm
            (Spec.preimage p).hom.toIntAlgHom)))))).toRingHom = (Spec.preimage p).hom := by
      refine RingHom.ext fun f => ?_
      have hf := congrArg (fun φ : AddMonoidAlgebra ℤ L →ₐ[ℤ] K => φ f)
        ((AddMonoidAlgebra.lift ℤ K L).apply_symm_apply (Spec.preimage p).hom.toIntAlgHom)
      exact hf
    simp only [h, CommRingCat.ofHom_hom, Spec.map_preimage]

theorem latticeTorus_points_natural (L : Type) [AddCommGroup L] {K' : Type} [CommRing K']
    (f : K →+* K') (x : L →+ Additive Kˣ) :
    Spec.map (CommRingCat.ofHom f) ≫ (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K L
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft x))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ torusScheme ℤ L) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K' L ((Units.coeHom K').comp
        (AddMonoidHom.toMultiplicativeLeft
          ((MonoidHom.toAdditive (Units.map (f : K →* K'))).comp x)))).toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun v => ?_)
  simp [AddMonoidAlgebra.of_apply]

theorem latticeTorus_character_preimage_single (L : Type) [AddCommGroup L]
    (p : Spec (CommRingCat.of K) ⟶ torusScheme ℤ L) (v : L) (n : ℤ) :
    (Spec.preimage (p ≫ latticeTorus.character ℤ v)).hom (AddMonoidAlgebra.single n 1) =
      (Spec.preimage p).hom (AddMonoidAlgebra.single (n • v) 1) := by
  rw [← Spec.map_preimage p, latticeTorus.character, ← Spec.map_comp, Spec.preimage_map,
    Spec.preimage_map]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, zmultiplesHom_apply]

theorem latticeTorus_point_comp_character (L : Type) [AddCommGroup L] (x : L →+ Additive Kˣ)
    (v : L) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K L
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft x))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ torusScheme ℤ L) ≫ latticeTorus.character ℤ v =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K ℤ ((Units.coeHom K).comp
        (AddMonoidHom.toMultiplicativeLeft (zmultiplesHom (Additive Kˣ) (x v))))).toRingHom) := by
  rw [latticeTorus.character, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun n => ?_)
  simp [AddMonoidAlgebra.of_apply, -LaurentPolynomial.single_eq_C_mul_T]


theorem aTorus_points_bijective :
    Function.Bijective fun a : s.quasidualLattice →+ Additive Kˣ =>
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K s.quasidualLattice
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft a))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ s.aTorus) :=
  latticeTorus_points_bijective _

theorem aTorus_points_natural {K' : Type} [CommRing K'] (f : K →+* K')
    (a : s.quasidualLattice →+ Additive Kˣ) :
    Spec.map (CommRingCat.ofHom f) ≫ (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K
        s.quasidualLattice ((Units.coeHom K).comp
          (AddMonoidHom.toMultiplicativeLeft a))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ s.aTorus) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K' s.quasidualLattice
        ((Units.coeHom K').comp (AddMonoidHom.toMultiplicativeLeft
          ((MonoidHom.toAdditive (Units.map (f : K →* K'))).comp a)))).toRingHom) :=
  latticeTorus_points_natural _ f a

theorem coe_quasidualBasis_eq_quasidual [DecidableEq I] (i : I) :
    (s.quasidualBasis i : Λ →ₗ[ℤ] ℚ) = s.quasidual i :=
  congrArg Subtype.val (Module.Basis.span_apply _ i)

theorem aCoordinate_preimage_single [DecidableEq I] (p : Spec (CommRingCat.of K) ⟶ s.aTorus)
    (i : I) (n : ℤ) :
    (Spec.preimage (p ≫ s.aCoordinate i)).hom (AddMonoidAlgebra.single n 1) =
      (Spec.preimage p).hom (AddMonoidAlgebra.single (n • s.quasidualBasis i) 1) :=
  latticeTorus_character_preimage_single _ p _ n

theorem aCoordinate_point [DecidableEq I] (a : s.quasidualLattice →+ Additive Kˣ) (i : I) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K s.quasidualLattice
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft a))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ s.aTorus) ≫ s.aCoordinate i =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K ℤ ((Units.coeHom K).comp
        (AddMonoidHom.toMultiplicativeLeft
          (zmultiplesHom (Additive Kˣ) (a (s.quasidualBasis i)))))).toRingHom) :=
  latticeTorus_point_comp_character _ a _

theorem aCoordinate_point_apply [DecidableEq I] (a : s.quasidualLattice →+ Additive Kˣ) (i : I) :
    (Spec.preimage ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K s.quasidualLattice
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft a))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ s.aTorus) ≫ s.aCoordinate i)).hom
        (AddMonoidAlgebra.single 1 1) = ((a (s.quasidualBasis i)).toMul : K) := by
  rw [aCoordinate_preimage_single, Spec.preimage_map, one_zsmul]
  simp


theorem xTorus_points_bijective :
    Function.Bijective fun x : Λ →+ Additive Kˣ =>
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K Λ
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft x))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ s.xTorus) :=
  latticeTorus_points_bijective _

theorem xCoordinate_preimage_single (p : Spec (CommRingCat.of K) ⟶ s.xTorus) (i : I) (n : ℤ) :
    (Spec.preimage (p ≫ s.xCoordinate i)).hom (AddMonoidAlgebra.single n 1) =
      (Spec.preimage p).hom (AddMonoidAlgebra.single (n • s.basis i) 1) :=
  latticeTorus_character_preimage_single _ p _ n

theorem xCoordinate_point (x : Λ →+ Additive Kˣ) (i : I) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K Λ
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft x))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ s.xTorus) ≫ s.xCoordinate i =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K ℤ ((Units.coeHom K).comp
        (AddMonoidHom.toMultiplicativeLeft
          (zmultiplesHom (Additive Kˣ) (x (s.basis i)))))).toRingHom) :=
  latticeTorus_point_comp_character _ x _

theorem xCoordinate_point_apply (x : Λ →+ Additive Kˣ) (i : I) :
    (Spec.preimage ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K Λ
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft x))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ s.xTorus) ≫ s.xCoordinate i)).hom
        (AddMonoidAlgebra.single 1 1) = ((x (s.basis i)).toMul : K) := by
  rw [xCoordinate_preimage_single, Spec.preimage_map, one_zsmul]
  simp


open MonObj

theorem mapDomainAlgHom_zmultiplesHom_convMul (L : Type) [AddCommGroup L] (v w : L) :
    (WithConv.toConv (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (zmultiplesHom L v)) *
      WithConv.toConv (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (zmultiplesHom L w)) :
        WithConv (AddMonoidAlgebra ℤ ℤ →ₐ[ℤ] AddMonoidAlgebra ℤ L)) =
      WithConv.toConv (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (zmultiplesHom L (v + w))) := by
  apply WithConv.ofConv_injective
  refine AlgHom.coe_ringHom_injective (AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _)
    (MonoidHom.ext fun n => ?_))
  simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_coe, RingHom.coe_coe]
  rw [AlgHom.convMul_apply]
  simp [AddMonoidAlgebra.single_mul_single, smul_add, -LaurentPolynomial.single_eq_C_mul_T]

theorem latticeTorus_character_eq_bialgSpec_map (L : Type) [AddCommGroup L] (v : L) :
    ((bialgSpec (CommRingCat.of ℤ)).map (CommBialgCat.ofHom
      (AddMonoidAlgebra.mapDomainBialgHom ℤ (zmultiplesHom L v))).op).hom =
      Over.homMk (U := (torusScheme ℤ L).asOver (Spec (.of ℤ)))
        (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (latticeTorus.character ℤ v)
        (specZIsTerminal.hom_ext _ _) :=
  Over.OverMorphism.ext rfl

theorem latticeTorus_character_isMonHom (L : Type) [AddCommGroup L] (v : L) :
    IsMonHom (Over.homMk (U := (torusScheme ℤ L).asOver (Spec (.of ℤ)))
      (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (latticeTorus.character ℤ v)
      (specZIsTerminal.hom_ext _ _)) := by
  rw [← latticeTorus_character_eq_bialgSpec_map]
  exact Mon.Hom.isMonHom_hom _

theorem latticeTorus_character_add (L : Type) [AddCommGroup L] (v w : L) :
    Over.homMk (U := (torusScheme ℤ L).asOver (Spec (.of ℤ)))
        (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (latticeTorus.character ℤ (v + w))
        (specZIsTerminal.hom_ext _ _) =
      Over.homMk (U := (torusScheme ℤ L).asOver (Spec (.of ℤ)))
          (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (latticeTorus.character ℤ v)
          (specZIsTerminal.hom_ext _ _) *
        Over.homMk (U := (torusScheme ℤ L).asOver (Spec (.of ℤ)))
          (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (latticeTorus.character ℤ w)
          (specZIsTerminal.hom_ext _ _) := by
  have h : ∀ u : L, Over.homMk (U := (torusScheme ℤ L).asOver (Spec (.of ℤ)))
      (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (latticeTorus.character ℤ u)
      (specZIsTerminal.hom_ext _ _) =
      Spec.mapMulEquiv (WithConv.toConv (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ
        (zmultiplesHom L u))) := fun u => Over.OverMorphism.ext rfl
  rw [h, h, h, ← map_mul, mapDomainAlgHom_zmultiplesHom_convMul]

theorem latticeTorus_character_injective (L : Type) [AddCommGroup L] {v w : L}
    (h : latticeTorus.character ℤ v = latticeTorus.character ℤ w) : v = w := by
  have h' := congrArg (fun q => (Spec.preimage q).hom (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ))) h
  simp only [latticeTorus.character, Spec.preimage_map, CommRingCat.hom_ofHom,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    zmultiplesHom_apply, one_zsmul] at h'
  exact AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h'

theorem latticeTorus_exists_character_eq (L : Type) [AddCommGroup L]
    (χ : (torusScheme ℤ L).asOver (Spec (.of ℤ)) ⟶ (torusScheme ℤ ℤ).asOver (Spec (.of ℤ)))
    (hχ : IsMonHom χ) : ∃ v : L, χ.left = latticeTorus.character ℤ v := by
  let m : (bialgSpec (CommRingCat.of ℤ)).obj (.op (CommBialgCat.of ℤ (AddMonoidAlgebra ℤ L))) ⟶
      (bialgSpec (CommRingCat.of ℤ)).obj (.op (CommBialgCat.of ℤ (AddMonoidAlgebra ℤ ℤ))) :=
    { hom := χ, isMonHom_hom := hχ }
  let g := AddMonoidAlgebra.mapDomainOfBialgHom (bialgSpec.fullyFaithful.preimage m).unop.hom
  refine ⟨g 1, ?_⟩
  have h1 := bialgSpec.fullyFaithful.map_preimage m
  have h3 : g = zmultiplesHom L (g 1) := by ext; simp
  have h4 : bialgSpec.fullyFaithful.preimage m = (CommBialgCat.ofHom
      (AddMonoidAlgebra.mapDomainBialgHom ℤ (zmultiplesHom L (g 1)))).op := by
    rw [← h3, AddMonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom]
    rfl
  rw [h4] at h1
  exact (congrArg (fun q => q.hom.left) h1).symm.trans
    (congrArg Over.Hom.left (latticeTorus_character_eq_bialgSpec_map L (g 1)))

theorem xCoordinate_basis_of_characters :
    (∀ i, IsMonHom (Over.homMk (U := s.xTorus.asOver (Spec (.of ℤ)))
      (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (s.xCoordinate i)
      (specZIsTerminal.hom_ext _ _))) ∧
    (∀ χ : s.xTorus.asOver (Spec (.of ℤ)) ⟶ (torusScheme ℤ ℤ).asOver (Spec (.of ℤ)),
      IsMonHom χ ↔ ∃ n : I → ℤ, χ = ∏ i, Over.homMk (U := s.xTorus.asOver (Spec (.of ℤ)))
        (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (s.xCoordinate i)
        (specZIsTerminal.hom_ext _ _) ^ n i) ∧
    ∀ n m : I → ℤ, (∏ i, Over.homMk (U := s.xTorus.asOver (Spec (.of ℤ)))
        (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (s.xCoordinate i)
        (specZIsTerminal.hom_ext _ _) ^ n i) =
      (∏ i, Over.homMk (U := s.xTorus.asOver (Spec (.of ℤ)))
        (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (s.xCoordinate i)
        (specZIsTerminal.hom_ext _ _) ^ m i) → n = m := by
  let φ : Multiplicative Λ →* (s.xTorus.asOver (Spec (.of ℤ)) ⟶
      (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) :=
    MonoidHom.mk' (fun u => Over.homMk (U := (torusScheme ℤ Λ).asOver (Spec (.of ℤ)))
      (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ)))
      (latticeTorus.character ℤ (Multiplicative.toAdd u)) (specZIsTerminal.hom_ext _ _))
      (fun u u' => latticeTorus_character_add Λ _ _)
  have hprod : ∀ n : I → ℤ, (∏ i, Over.homMk (U := s.xTorus.asOver (Spec (.of ℤ)))
      (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (s.xCoordinate i)
      (specZIsTerminal.hom_ext _ _) ^ n i) =
      φ (Multiplicative.ofAdd (s.basis.equivFun.symm n)) := by
    intro n
    rw [Module.Basis.equivFun_symm_apply, ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ofAdd_zsmul, map_zpow]
    rfl
  refine ⟨fun i => latticeTorus_character_isMonHom Λ (s.basis i), fun χ => ⟨fun hχ => ?_, ?_⟩,
    fun n m h => ?_⟩
  · obtain ⟨v, hv⟩ := latticeTorus_exists_character_eq Λ χ hχ
    refine ⟨s.basis.equivFun v, ?_⟩
    rw [hprod, s.basis.equivFun.symm_apply_apply]
    exact Over.OverMorphism.ext hv
  · rintro ⟨n, rfl⟩
    rw [hprod]
    exact latticeTorus_character_isMonHom Λ _
  · rw [hprod, hprod] at h
    exact s.basis.equivFun.symm.injective
      (latticeTorus_character_injective Λ (congrArg Over.Hom.left h))

theorem xCoordinate_character_eq_prod_unique
    (χ : s.xTorus.asOver (Spec (.of ℤ)) ⟶ (torusScheme ℤ ℤ).asOver (Spec (.of ℤ)))
    (hχ : IsMonHom χ) :
    ∃! n : I → ℤ, χ = ∏ i, Over.homMk (U := s.xTorus.asOver (Spec (.of ℤ)))
      (V := (torusScheme ℤ ℤ).asOver (Spec (.of ℤ))) (s.xCoordinate i)
      (specZIsTerminal.hom_ext _ _) ^ n i := by
  obtain ⟨-, hgen, hind⟩ := s.xCoordinate_basis_of_characters
  obtain ⟨n, hn⟩ := (hgen χ).1 hχ
  exact ⟨n, hn, fun m hm => hind m n (hm.symm.trans hn)⟩

end ClusterEnsemble.LatticeSeed

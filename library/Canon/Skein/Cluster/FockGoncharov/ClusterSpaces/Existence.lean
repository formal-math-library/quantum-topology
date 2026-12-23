import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Glued


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace BirationalLocus

variable {T S : Scheme.{0}}

theorem apply_genericPoint [IsIntegral T] [IsIntegral S] (f : T.PartialMap S)
    (e : Spec T.functionField ⟶ Spec S.functionField)
    (hf : f.fromFunctionField = e ≫ S.fromSpecStalk (genericPoint S))
    (hx : genericPoint T ∈ f.domain) : f.hom ⟨genericPoint T, hx⟩ = genericPoint S := by
  let pt : Spec T.functionField := IsLocalRing.closedPoint T.functionField
  have h := congrArg (fun k : Spec T.functionField ⟶ S => k pt) hf
  have h1 : f.domain.fromSpecStalkOfMem (genericPoint T) hx pt = ⟨genericPoint T, hx⟩ := by
    apply Subtype.ext
    have k := congrArg (fun k : Spec T.functionField ⟶ T => k pt)
      (Scheme.Opens.fromSpecStalkOfMem_ι f.domain (genericPoint T) hx)
    simp only [Scheme.fromSpecStalk_closedPoint, pt] at k
    exact k
  have : Subsingleton (Spec S.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum S.functionField))
  have h3 : (e ≫ S.fromSpecStalk (genericPoint S)) pt = genericPoint S := by
    have h5 : e pt = (IsLocalRing.closedPoint S.functionField : Spec S.functionField) :=
      Subsingleton.elim _ _
    rw [Scheme.Hom.comp_apply, h5]
    exact Scheme.fromSpecStalk_closedPoint
  have h4 : f.fromFunctionField pt = f.hom ⟨genericPoint T, hx⟩ := by
    change (f.domain.fromSpecStalkOfMem _ _ ≫ f.hom) pt = _
    rw [Scheme.Hom.comp_apply, h1]
  exact h4.symm.trans (h.trans h3)

theorem exists_comp_eq_ι [IsIntegral T] [IsIntegral S] (f : T.PartialMap S) (g : S.PartialMap T)
    (e : Spec T.functionField ⟶ Spec S.functionField)
    (hf : f.fromFunctionField = e ≫ S.fromSpecStalk (genericPoint S))
    (hg : e ≫ g.fromFunctionField = T.fromSpecStalk (genericPoint T)) :
    ∃ (U : T.Opens) (hU : U ≤ f.domain) (k : U.toScheme ⟶ g.domain.toScheme),
      genericPoint T ∈ U ∧ k ≫ g.domain.ι = T.homOfLE hU ≫ f.hom ∧ k ≫ g.hom = U.ι := by
  have hη : genericPoint T ∈ f.domain :=
    (genericPoint_specializes _).mem_open f.domain.2 f.dense_domain.nonempty.choose_spec
  have hζ : genericPoint S ∈ g.domain :=
    (genericPoint_specializes _).mem_open g.domain.2 g.dense_domain.nonempty.choose_spec
  have hfη := apply_genericPoint f e hf hη
  let V : f.domain.toScheme.Opens := f.hom ⁻¹ᵁ g.domain
  let W : T.Opens := f.domain.ι ''ᵁ V
  have hWD : W ≤ f.domain := f.domain.ι_image_le V
  have hηW : genericPoint T ∈ W :=
    ⟨⟨genericPoint T, hη⟩, show f.hom ⟨genericPoint T, hη⟩ ∈ g.domain by rw [hfη]; exact hζ, rfl⟩
  have hrange : Set.range (T.homOfLE hWD ≫ f.hom) ⊆ Set.range g.domain.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨y, hy, hyp⟩ := p.2
    have e1 : T.homOfLE hWD p = y := Subtype.ext ((Scheme.homOfLE_apply hWD p).trans hyp.symm)
    rw [Scheme.Hom.comp_apply, e1]
    exact hy
  let k := IsOpenImmersion.lift g.domain.ι (T.homOfLE hWD ≫ f.hom) hrange
  have hk : k ≫ g.domain.ι = T.homOfLE hWD ≫ f.hom := IsOpenImmersion.lift_fac _ _ _
  have hWdense : Dense (W : Set T) := W.2.dense ⟨_, hηW⟩
  let P₁ : T.PartialMap T := ⟨W, hWdense, k ≫ g.hom⟩
  let P₂ : T.PartialMap T := ⟨W, hWdense, W.ι⟩
  have key : P₁.fromSpecStalkOfMem hηW = P₂.fromSpecStalkOfMem hηW := by
    change W.fromSpecStalkOfMem _ hηW ≫ k ≫ g.hom = W.fromSpecStalkOfMem _ hηW ≫ W.ι
    rw [Scheme.Opens.fromSpecStalkOfMem_ι]
    have h1 : W.fromSpecStalkOfMem _ hηW ≫ k =
        e ≫ g.domain.fromSpecStalkOfMem _ hζ := by
      rw [← cancel_mono g.domain.ι, Category.assoc, hk, Category.assoc,
        Scheme.Opens.fromSpecStalkOfMem_ι, ← hf]
      exact f.fromSpecStalkOfMem_restrict hWdense hWD hηW
    rw [reassoc_of% h1]
    exact hg
  obtain ⟨W₀, hW₀, hW₀l, hW₀r, heq⟩ :=
    Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq P₁ P₂ hηW hηW key
  refine ⟨W₀, hW₀l.trans hWD, T.homOfLE hW₀l ≫ k, ?_, ?_, ?_⟩
  · exact (genericPoint_specializes _).mem_open W₀.2 hW₀.nonempty.choose_spec
  · rw [Category.assoc, hk, Scheme.homOfLE_homOfLE_assoc]
  · rw [Category.assoc]
    exact heq.trans (Scheme.homOfLE_ι _ _)

theorem exists_isOpenImmersion (f : T.PartialMap S) (g : S.PartialMap T)
    (U₁ : T.Opens) (hU₁ : U₁ ≤ f.domain) (k₁ : U₁.toScheme ⟶ g.domain.toScheme)
    (hk₁ : k₁ ≫ g.domain.ι = T.homOfLE hU₁ ≫ f.hom) (hk₁' : k₁ ≫ g.hom = U₁.ι)
    (U₂ : S.Opens) (hU₂ : U₂ ≤ g.domain) (k₂ : U₂.toScheme ⟶ f.domain.toScheme)
    (hk₂ : k₂ ≫ f.domain.ι = S.homOfLE hU₂ ≫ g.hom) (hk₂' : k₂ ≫ f.hom = U₂.ι)
    (x : T) (hx : x ∈ U₁) (hfx : (k₁ ≫ g.domain.ι) ⟨x, hx⟩ ∈ U₂) :
    ∃ (A : T.Opens) (hA : A ≤ f.domain), x ∈ A ∧ IsOpenImmersion (T.homOfLE hA ≫ f.hom) := by
  let A : T.Opens := U₁.ι ''ᵁ ((k₁ ≫ g.domain.ι) ⁻¹ᵁ U₂)
  let B : S.Opens := U₂.ι ''ᵁ ((k₂ ≫ f.domain.ι) ⁻¹ᵁ U₁)
  have hA1 : A ≤ U₁ := U₁.ι_image_le _
  have hB2 : B ≤ U₂ := U₂.ι_image_le _
  have hAD : A ≤ f.domain := hA1.trans hU₁
  have hBE : B ≤ g.domain := hB2.trans hU₂
  have hra : Set.range (T.homOfLE hAD ≫ f.hom) ⊆ Set.range B.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨y, hy, hyp⟩ := p.2
    have e1 : (T.homOfLE hAD ≫ f.hom) p = (k₁ ≫ g.domain.ι) y := by
      rw [hk₁, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      congr 1
      exact Subtype.ext ((Scheme.homOfLE_apply _ p).trans
        (hyp.symm.trans (Scheme.homOfLE_apply _ y).symm))
    rw [e1]
    let z : U₂.toScheme := ⟨_, hy⟩
    have e2 : S.homOfLE hU₂ z = k₁ y :=
      Subtype.ext (by rw [Scheme.homOfLE_apply]; exact Scheme.Hom.comp_apply _ _ _)
    refine ⟨z, ?_, rfl⟩
    show (k₂ ≫ f.domain.ι) z ∈ U₁
    rw [hk₂, Scheme.Hom.comp_apply, e2, ← Scheme.Hom.comp_apply, hk₁']
    exact (U₁.ι_apply y ▸ y.2 : _)
  have hrb : Set.range (S.homOfLE hBE ≫ g.hom) ⊆ Set.range A.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨y, hy, hyp⟩ := p.2
    have e1 : (S.homOfLE hBE ≫ g.hom) p = (k₂ ≫ f.domain.ι) y := by
      rw [hk₂, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      congr 1
      exact Subtype.ext ((Scheme.homOfLE_apply _ p).trans
        (hyp.symm.trans (Scheme.homOfLE_apply _ y).symm))
    rw [e1]
    let z : U₁.toScheme := ⟨_, hy⟩
    have e2 : T.homOfLE hU₁ z = k₂ y :=
      Subtype.ext (by rw [Scheme.homOfLE_apply]; exact Scheme.Hom.comp_apply _ _ _)
    refine ⟨z, ?_, rfl⟩
    show (k₁ ≫ g.domain.ι) z ∈ U₂
    rw [hk₁, Scheme.Hom.comp_apply, e2, ← Scheme.Hom.comp_apply, hk₂']
    exact (U₂.ι_apply y ▸ y.2 : _)
  let a := IsOpenImmersion.lift B.ι (T.homOfLE hAD ≫ f.hom) hra
  let b := IsOpenImmersion.lift A.ι (S.homOfLE hBE ≫ g.hom) hrb
  have ha : a ≫ B.ι = T.homOfLE hAD ≫ f.hom := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ A.ι = S.homOfLE hBE ≫ g.hom := IsOpenImmersion.lift_fac _ _ _
  have ha' : a ≫ S.homOfLE hBE = T.homOfLE hA1 ≫ k₁ := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Scheme.homOfLE_ι, ha, Category.assoc, hk₁,
      Scheme.homOfLE_homOfLE_assoc]
  have hb' : b ≫ T.homOfLE hAD = S.homOfLE hB2 ≫ k₂ := by
    rw [← cancel_mono f.domain.ι, Category.assoc, Scheme.homOfLE_ι, hb, Category.assoc, hk₂,
      Scheme.homOfLE_homOfLE_assoc]
  have hab : a ≫ b = 𝟙 _ := by
    rw [← cancel_mono A.ι, Category.assoc, hb, ← Category.assoc, ha', Category.assoc, hk₁',
      Scheme.homOfLE_ι, Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    rw [← cancel_mono B.ι, Category.assoc, ha, ← Category.assoc, hb', Category.assoc, hk₂',
      Scheme.homOfLE_ι, Category.id_comp]
  have : IsIso a := ⟨b, hab, hba⟩
  refine ⟨A, hAD, ⟨⟨x, hx⟩, hfx, rfl⟩, ?_⟩
  rw [← ha]
  infer_instance

theorem exists_isOpenImmersion_of_generic [IsIntegral T] [IsIntegral S]
    (f : T.PartialMap S) (g : S.PartialMap T)
    (e : Spec T.functionField ⟶ Spec S.functionField)
    (e' : Spec S.functionField ⟶ Spec T.functionField)
    (hf : f.fromFunctionField = e ≫ S.fromSpecStalk (genericPoint S))
    (hg : g.fromFunctionField = e' ≫ T.fromSpecStalk (genericPoint T))
    (hfg : e ≫ g.fromFunctionField = T.fromSpecStalk (genericPoint T))
    (hgf : e' ≫ f.fromFunctionField = S.fromSpecStalk (genericPoint S)) :
    ∃ (A : T.Opens) (hA : A ≤ f.domain), Nonempty A ∧
      IsOpenImmersion (T.homOfLE hA ≫ f.hom) := by
  obtain ⟨U₁, hU₁, k₁, hη₁, hk₁, hk₁'⟩ := exists_comp_eq_ι f g e hf hfg
  obtain ⟨U₂, hU₂, k₂, hζ₂, hk₂, hk₂'⟩ := exists_comp_eq_ι g f e' hg hgf
  have hfx : (k₁ ≫ g.domain.ι) ⟨genericPoint T, hη₁⟩ ∈ U₂ := by
    rw [hk₁]
    change f.hom (T.homOfLE hU₁ ⟨genericPoint T, hη₁⟩) ∈ U₂
    rw [Scheme.homOfLE_apply', apply_genericPoint f e hf]
    exact hζ₂
  obtain ⟨A, hA, hxA, hA'⟩ :=
    exists_isOpenImmersion f g U₁ hU₁ k₁ hk₁ hk₁' U₂ hU₂ k₂ hk₂ hk₂' _ hη₁ hfx
  exact ⟨A, hA, ⟨⟨_, hxA⟩⟩, hA'⟩

end BirationalLocus

namespace AlgebraicGeometry.PositiveSpace

open GluedComparison OpenImmersionLocus

theorem fromSpecStalk_genericPoint (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] :
    (torusScheme ℤ Λ).fromSpecStalk (genericPoint _) =
      Spec.map (CommRingCat.ofHom (algebraMap (AddMonoidAlgebra ℤ Λ)
        (torusScheme ℤ Λ).functionField)) :=
  Spec.fromSpecStalk_eq _ _

variable {X : PositiveSpace.{0}} {α₀ : X.G}

theorem fromFunctionField_toPartialMap (c d : Σ α : X.G, α ⟶ α₀) :
    (transitionRationalMap c d).toPartialMap.fromFunctionField =
      Spec.map (CommRingCat.ofHom (transitionFunctionField c d)) ≫
        (torusScheme ℤ (X.ψ.obj c.1).Λ).fromSpecStalk (genericPoint _) := by
  rw [← Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.toRationalMap_toPartialMap, fromFunctionField_transitionRationalMap,
    fromSpecStalk_genericPoint, transitionGeneric, ← Spec.map_comp]
  rfl

theorem comp_fromFunctionField_toPartialMap (c d : Σ α : X.G, α ⟶ α₀) :
    Spec.map (CommRingCat.ofHom (transitionFunctionField c d)) ≫
        (transitionRationalMap d c).toPartialMap.fromFunctionField =
      (torusScheme ℤ (X.ψ.obj d.1).Λ).fromSpecStalk (genericPoint _) := by
  have h : CommRingCat.ofHom (transitionFunctionField d c) ≫
      CommRingCat.ofHom (transitionFunctionField c d) = 𝟙 _ := by
    refine CommRingCat.hom_ext (RingHom.ext fun F => ?_)
    exact (transitionFunctionField_comp d c d F).trans (transitionFunctionField_self d F)
  rw [fromFunctionField_toPartialMap, ← Category.assoc, ← Spec.map_comp, h, Spec.map_id,
    Category.id_comp]

theorem exists_isOpenImmersion_transition (c d : Σ α : X.G, α ⟶ α₀) :
    ∃ (A : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens)
      (hA : A ≤ (transitionRationalMap c d).toPartialMap.domain), Nonempty A ∧
      IsOpenImmersion ((torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE hA ≫
        (transitionRationalMap c d).toPartialMap.hom) :=
  BirationalLocus.exists_isOpenImmersion_of_generic _ _ _ _
    (fromFunctionField_toPartialMap c d) (fromFunctionField_toPartialMap d c)
    (comp_fromFunctionField_toPartialMap c d) (comp_fromFunctionField_toPartialMap d c)

theorem nonempty_transitionDomain (c d : Σ α : X.G, α ⟶ α₀) :
    Nonempty (transitionDomain c d) := by
  obtain ⟨A, hA, ⟨p⟩, hoi⟩ := exists_isOpenImmersion_transition c d
  have : Nonempty A := ⟨p⟩
  have : Nonempty A.toScheme := ⟨p⟩
  have hP : (⟨A, dense_of_nonempty A, (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE hA ≫
      (transitionRationalMap c d).toPartialMap.hom⟩ :
        (torusScheme ℤ (X.ψ.obj d.1).Λ).PartialMap _).toRationalMap =
      transitionRationalMap c d :=
    ((transitionRationalMap c d).toPartialMap.restrict_toRationalMap A _ hA).trans
      (Scheme.RationalMap.toRationalMap_toPartialMap _)
  have hc := isCompatible_of_toRationalMap_eq c d A _ hP
  exact ⟨⟨p.1, le_transitionDomain c d A _ hc p.2⟩⟩

variable (X α₀) in
def gluedScheme : X.GluedScheme α₀ :=
  gluedSchemeOfNonempty nonempty_transitionDomain

theorem nonempty_gluedScheme : Nonempty (X.GluedScheme α₀) :=
  ⟨gluedScheme X α₀⟩

end AlgebraicGeometry.PositiveSpace

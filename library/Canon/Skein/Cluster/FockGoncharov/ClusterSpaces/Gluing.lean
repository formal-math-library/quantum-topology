import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Comparison


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.PositiveSpace

variable {X : PositiveSpace.{0}} {α₀ : X.G}

def transitionFunctionField (c d : Σ α : X.G, α ⟶ α₀) :
    (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField →+*
      (torusScheme ℤ (X.ψ.obj d.1).Λ).functionField :=
  (latticeTorus.functionFieldEquiv _).symm.toRingHom.comp
    ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback.toRingHom.comp
      (latticeTorus.functionFieldEquiv _).toRingHom)

theorem pullback_map_comp {a b e : X.G} (f : a ⟶ b) (g : b ⟶ e)
    (F : (torusScheme ℚ (X.ψ.obj e).Λ).functionField) :
    (X.ψ.map (f ≫ g)).pullback F = (X.ψ.map f).pullback ((X.ψ.map g).pullback F) := by
  rw [Functor.map_comp]
  rfl

theorem pullback_map_id (a : X.G) (F : (torusScheme ℚ (X.ψ.obj a).Λ).functionField) :
    (X.ψ.map (𝟙 a)).pullback F = F :=
  (congrArg (fun h : X.ψ.obj a ⟶ X.ψ.obj a => h.pullback F) (X.ψ.map_id a)).trans rfl

theorem transitionFunctionField_comp (a b c : Σ α : X.G, α ⟶ α₀)
    (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    transitionFunctionField b a (transitionFunctionField c b F) =
      transitionFunctionField c a F := by
  simp only [transitionFunctionField, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  rw [← pullback_map_comp]
  congr 3
  simp

theorem transitionFunctionField_self (c : Σ α : X.G, α ⟶ α₀)
    (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    transitionFunctionField c c F = F := by
  simp only [transitionFunctionField, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, Groupoid.comp_inv, pullback_map_id, RingEquiv.symm_apply_apply]

def IsCompatible (c d : Σ α : X.G, α ⟶ α₀) {W : Scheme.{0}} [IsIntegral W]
    (j : W ⟶ torusScheme ℤ (X.ψ.obj d.1).Λ) (g : W ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ)
    [IsOpenImmersion j] [IsOpenImmersion g] : Prop :=
  ∀ F, g.functionFieldPullback.hom F = j.functionFieldPullback.hom (transitionFunctionField c d F)

namespace IsCompatible

variable {W W' : Scheme.{0}} [IsIntegral W] [IsIntegral W']

theorem refl (c : Σ α : X.G, α ⟶ α₀) (j : W ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ)
    [IsOpenImmersion j] : IsCompatible c c j j := fun F => by
  rw [transitionFunctionField_self]

theorem symm {c d : Σ α : X.G, α ⟶ α₀} {j : W ⟶ torusScheme ℤ (X.ψ.obj d.1).Λ}
    {g : W ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ} [IsOpenImmersion j] [IsOpenImmersion g]
    (h : IsCompatible c d j g) : IsCompatible d c g j := fun F => by
  rw [h, transitionFunctionField_comp, transitionFunctionField_self]

theorem trans {a b c : Σ α : X.G, α ⟶ α₀} {j : W ⟶ torusScheme ℤ (X.ψ.obj a.1).Λ}
    {g : W ⟶ torusScheme ℤ (X.ψ.obj b.1).Λ} {h : W ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ}
    [IsOpenImmersion j] [IsOpenImmersion g] [IsOpenImmersion h]
    (h₁ : IsCompatible b a j g) (h₂ : IsCompatible c b g h) : IsCompatible c a j h := fun F => by
  rw [h₂, h₁, transitionFunctionField_comp]

theorem comp_left {c d : Σ α : X.G, α ⟶ α₀} {j : W ⟶ torusScheme ℤ (X.ψ.obj d.1).Λ}
    {g : W ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ} [IsOpenImmersion j] [IsOpenImmersion g]
    (k : W' ⟶ W) [IsOpenImmersion k] (h : IsCompatible c d j g) :
    IsCompatible c d (k ≫ j) (k ≫ g) := fun F => by
  rw [GluedComparison.functionFieldPullback_comp_apply,
    GluedComparison.functionFieldPullback_comp_apply, h]

theorem of_eq {c d : Σ α : X.G, α ⟶ α₀} {j j' : W ⟶ torusScheme ℤ (X.ψ.obj d.1).Λ}
    {g g' : W ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ} [IsOpenImmersion j] [IsOpenImmersion g]
    [IsOpenImmersion j'] [IsOpenImmersion g'] (h : IsCompatible c d j g) (hj : j = j')
    (hg : g = g') : IsCompatible c d j' g' := by
  subst hj hg
  exact h

theorem eq {c d : Σ α : X.G, α ⟶ α₀} {j : W ⟶ torusScheme ℤ (X.ψ.obj d.1).Λ}
    {g₁ g₂ : W ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ} [IsOpenImmersion j] [IsOpenImmersion g₁]
    [IsOpenImmersion g₂] (h₁ : IsCompatible c d j g₁) (h₂ : IsCompatible c d j g₂) : g₁ = g₂ := by
  refine MonomialGluing.ext_of_germ _ _ fun x => ?_
  rw [MonomialGluing.appTop_germ, MonomialGluing.appTop_germ, h₁, h₂]

end IsCompatible

variable (X α₀) in
structure TransitionLoci where
  domain : (Σ α : X.G, α ⟶ α₀) → ∀ d : Σ α : X.G, α ⟶ α₀,
    (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens
  [nonempty_domain : ∀ c d, Nonempty (domain c d)]
  map : ∀ c d, (domain c d).toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ
  [isOpenImmersion_map : ∀ c d, IsOpenImmersion (map c d)]
  isCompatible_map : ∀ c d, IsCompatible c d (domain c d).ι (map c d)
  le_domain : ∀ c d (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ],
    IsCompatible c d U.ι φ → U ≤ domain c d

namespace TransitionLoci

attribute [instance] nonempty_domain isOpenImmersion_map

variable (L : X.TransitionLoci α₀)

theorem opensRange_le {c d : Σ α : X.G, α ⟶ α₀} {W : Scheme.{0}} [IsIntegral W]
    {j : W ⟶ torusScheme ℤ (X.ψ.obj d.1).Λ} {g : W ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ}
    [IsOpenImmersion j] [IsOpenImmersion g] (h : IsCompatible c d j g) :
    j.opensRange ≤ L.domain c d := by
  have : Nonempty j.opensRange := ⟨⟨j (genericPoint W), genericPoint W, rfl⟩⟩
  refine L.le_domain c d _ (j.isoOpensRange.inv ≫ g) ?_
  exact (h.comp_left j.isoOpensRange.inv).of_eq
    ((Iso.inv_comp_eq _).2 (Scheme.Hom.isoOpensRange_hom_ι j).symm) rfl

theorem domain_self (c : Σ α : X.G, α ⟶ α₀) : L.domain c c = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  exact L.opensRange_le (IsCompatible.refl c (𝟙 (torusScheme ℤ (X.ψ.obj c.1).Λ))) ⟨x, rfl⟩

theorem map_self (c : Σ α : X.G, α ⟶ α₀) : L.map c c = (L.domain c c).ι :=
  (L.isCompatible_map c c).eq (IsCompatible.refl c _)

theorem range_map_subset (c d : Σ α : X.G, α ⟶ α₀) :
    Set.range (L.map d c) ⊆ Set.range (L.domain c d).ι := by
  rw [Scheme.Opens.range_ι]
  exact L.opensRange_le (L.isCompatible_map d c).symm

def trans (c d : Σ α : X.G, α ⟶ α₀) : (L.domain d c).toScheme ⟶ (L.domain c d).toScheme :=
  IsOpenImmersion.lift (L.domain c d).ι (L.map d c) (L.range_map_subset c d)

@[reassoc]
theorem trans_ι (c d : Σ α : X.G, α ⟶ α₀) : L.trans c d ≫ (L.domain c d).ι = L.map d c :=
  IsOpenImmersion.lift_fac _ _ _

theorem genericPoint_mem {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    (U : (torusScheme ℤ Λ).Opens) [h : Nonempty U] : genericPoint (torusScheme ℤ Λ) ∈ U := by
  obtain ⟨⟨y, hy⟩⟩ := h
  exact (genericPoint_specializes y).mem_open U.2 hy

instance nonempty_pullback (c d e : Σ α : X.G, α ⟶ α₀) :
    Nonempty ↑(pullback (L.domain d c).ι (L.domain e c).ι) := by
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (L.domain d c).ι)
    (g := (L.domain e c).ι) ⟨_, genericPoint_mem (L.domain d c)⟩
    ⟨_, genericPoint_mem (L.domain e c)⟩ rfl
  exact ⟨z⟩

instance isIntegral_pullback (c d e : Σ α : X.G, α ⟶ α₀) :
    IsIntegral (pullback (L.domain d c).ι (L.domain e c).ι) :=
  isIntegral_of_isOpenImmersion (pullback.fst (L.domain d c).ι (L.domain e c).ι ≫ (L.domain d c).ι)

theorem range_fst_map_subset (c d e : Σ α : X.G, α ⟶ α₀) :
    Set.range (pullback.fst (L.domain d c).ι (L.domain e c).ι ≫ L.map d c) ⊆
      Set.range (L.domain e d).ι := by
  rw [Scheme.Opens.range_ι]
  have h₁ : IsCompatible c d (pullback.fst (L.domain d c).ι (L.domain e c).ι ≫ L.map d c)
      (pullback.fst (L.domain d c).ι (L.domain e c).ι ≫ (L.domain d c).ι) :=
    ((L.isCompatible_map d c).comp_left _).symm
  have h₂ : IsCompatible e c
      (pullback.fst (L.domain d c).ι (L.domain e c).ι ≫ (L.domain d c).ι)
      (pullback.snd (L.domain d c).ι (L.domain e c).ι ≫ L.map e c) :=
    ((L.isCompatible_map e c).comp_left _).of_eq pullback.condition.symm rfl
  exact L.opensRange_le (h₁.trans h₂)

def trans' (c d e : Σ α : X.G, α ⟶ α₀) :
    pullback (L.domain d c).ι (L.domain e c).ι ⟶ pullback (L.domain e d).ι (L.domain c d).ι :=
  pullback.lift (IsOpenImmersion.lift (L.domain e d).ι _ (L.range_fst_map_subset c d e))
    (pullback.fst _ _ ≫ L.trans c d)
    (by rw [IsOpenImmersion.lift_fac, Category.assoc, trans_ι])

theorem trans'_fst_ι (c d e : Σ α : X.G, α ⟶ α₀) :
    L.trans' c d e ≫ pullback.fst _ _ ≫ (L.domain e d).ι = pullback.fst _ _ ≫ L.map d c := by
  rw [trans', pullback.lift_fst_assoc, IsOpenImmersion.lift_fac]

theorem trans'_snd (c d e : Σ α : X.G, α ⟶ α₀) :
    L.trans' c d e ≫ pullback.snd _ _ = pullback.fst _ _ ≫ L.trans c d :=
  pullback.lift_snd _ _ _

instance isOpenImmersion_trans' (c d e : Σ α : X.G, α ⟶ α₀) :
    IsOpenImmersion (L.trans' c d e) := by
  have : IsOpenImmersion (L.trans' c d e ≫ pullback.fst _ _ ≫ (L.domain e d).ι) := by
    rw [trans'_fst_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ (pullback.fst _ _ ≫ (L.domain e d).ι)

theorem cocycle (c d e : Σ α : X.G, α ⟶ α₀) :
    L.trans' c d e ≫ L.trans' d e c ≫ L.trans' e c d = 𝟙 _ := by
  have x₁ := (L.isCompatible_map d c).comp_left (pullback.fst (L.domain d c).ι (L.domain e c).ι)
  have x₂ := ((L.isCompatible_map e d).comp_left (L.trans' c d e ≫ pullback.fst _ _)).of_eq
    (by rw [Category.assoc, trans'_fst_ι]) rfl
  have x₃ : IsCompatible c e ((L.trans' c d e ≫ pullback.fst _ _) ≫ L.map e d)
      (((L.trans' c d e ≫ L.trans' d e c) ≫ pullback.fst _ _) ≫ L.map c e) :=
    ((L.isCompatible_map c e).comp_left
      ((L.trans' c d e ≫ L.trans' d e c) ≫ pullback.fst _ _)).of_eq
      (by simp only [Category.assoc, trans'_fst_ι]) rfl
  have e₃ := (IsCompatible.refl c _).eq ((x₁.trans x₂).trans x₃)
  have key : (L.trans' c d e ≫ L.trans' d e c ≫ L.trans' e c d) ≫ pullback.fst _ _ ≫
      (L.domain d c).ι = pullback.fst _ _ ≫ (L.domain d c).ι := by
    simp only [Category.assoc, trans'_fst_ι] at e₃ ⊢
    exact e₃.symm
  have hfst : (L.trans' c d e ≫ L.trans' d e c ≫ L.trans' e c d) ≫ pullback.fst _ _ =
      pullback.fst _ _ := by
    rw [← cancel_mono (L.domain d c).ι, Category.assoc, key]
  have hsnd : (L.trans' c d e ≫ L.trans' d e c ≫ L.trans' e c d) ≫ pullback.snd _ _ =
      pullback.snd _ _ := by
    rw [← cancel_mono (L.domain e c).ι, Category.assoc, ← pullback.condition, ← Category.assoc,
      hfst, pullback.condition]
  exact pullback.hom_ext (by rw [hfst, Category.id_comp]) (by rw [hsnd, Category.id_comp])

def glueData : Scheme.GlueData.{0} where
  J := Σ α : X.G, α ⟶ α₀
  U c := torusScheme ℤ (X.ψ.obj c.1).Λ
  V p := (L.domain p.2 p.1).toScheme
  f c d := (L.domain d c).ι
  f_mono _ _ := inferInstance
  f_hasPullback _ _ _ := inferInstance
  f_id c := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
    have hx : x ∈ L.domain c c := by
      rw [L.domain_self]
      trivial
    exact ⟨⟨x, hx⟩, rfl⟩
  t c d := L.trans c d
  t_id c := by
    rw [← cancel_mono (L.domain c c).ι, trans_ι, map_self, Category.id_comp]
  t' c d e := L.trans' c d e
  t_fac c d e := L.trans'_snd c d e
  cocycle c d e := L.cocycle c d e
  f_open _ _ := inferInstance

def glued : Scheme.{0} :=
  L.glueData.glued

def chart (c : Σ α : X.G, α ⟶ α₀) : torusScheme ℤ (X.ψ.obj c.1).Λ ⟶ L.glued :=
  L.glueData.ι c

instance isOpenImmersion_chart (c : Σ α : X.G, α ⟶ α₀) : IsOpenImmersion (L.chart c) :=
  Scheme.GlueData.ι_isOpenImmersion L.glueData c

theorem iSup_opensRange_chart : ⨆ c, (L.chart c).opensRange = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨c, y, hy⟩ := Scheme.GlueData.ι_jointly_surjective L.glueData x
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨c, y, hy⟩

theorem map_chart (c d : Σ α : X.G, α ⟶ α₀) :
    L.map d c ≫ L.chart d = (L.domain d c).ι ≫ L.chart c := by
  rw [← trans_ι_assoc]
  exact Scheme.GlueData.glue_condition L.glueData c d

end TransitionLoci

end AlgebraicGeometry.PositiveSpace

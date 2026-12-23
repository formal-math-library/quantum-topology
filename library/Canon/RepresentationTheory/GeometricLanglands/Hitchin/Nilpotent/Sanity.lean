import Canon.RepresentationTheory.GeometricLanglands.Hitchin.Nilpotent

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.Bun

attribute [local instance] Over.grpObjMkPullbackSnd

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {q : X ⟶ Spec R} {𝒢 : Over X} [GrpObj 𝒢]
  (N : NilpotentConeDatum 𝒢)

/-- `Ad_g 0 = 0` for every `W`-point `g` of `𝒢`. -/
theorem NilpotentConeDatum.smul_zero_of {W : Over X} (g : W ⟶ 𝒢) :
    lift g (toUnit W ≫ N.zero ≫ N.incl) ≫ ModObj.smul (M := 𝒢) (X := N.lie) =
      toUnit W ≫ N.zero ≫ N.incl := by
  have h : lift g (toUnit W ≫ N.zero ≫ N.incl) =
      g ≫ lift (𝟙 𝒢) (toUnit 𝒢 ≫ N.zero ≫ N.incl) := by
    ext <;> simp
  rw [h, Category.assoc, N.smul_zero, comp_toUnit_assoc]

/-- A composite ending in `toUnit` followed by `v` is `toUnit ≫ v`. -/
theorem comp_comp_comp_toUnit {A B C D E : Over X} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (v : 𝟙_ (Over X) ⟶ E) : a ≫ b ≫ c ≫ toUnit D ≫ v = toUnit A ≫ v := by
  simp only [comp_toUnit_assoc]

/-- The zero Higgs field `(F, 0)` on a `𝒢`-bundle `F`. -/
def NilpotentHiggs.zero (a : Bun q 𝒢) : NilpotentHiggs q N :=
  ⟨{ toBun := a
     sec := toUnit _ ≫ N.zero ≫ N.incl
     isModHom := ⟨by
      have h : 𝒢 ◁ (toUnit a.torsor.tot ≫ N.zero ≫ N.incl) =
          lift (fst 𝒢 a.torsor.tot) (toUnit _ ≫ N.zero ≫ N.incl) := by
        ext <;> simp
      change _ ≫ _ = (𝒢 ◁ _) ≫ _
      rw [h, N.smul_zero_of, comp_toUnit_assoc]⟩ },
    ⟨toUnit _ ≫ N.zero, Category.assoc _ _ _⟩⟩

/-- The identity Lie datum of `P = L = G` (`iP = π = 𝟙`, `𝔭 = 𝔤`,
`toG = toL = ofL = 𝟙`). -/
def ParabolicLieDatum.id : ParabolicLieDatum N N (𝟙 𝒢) (𝟙 𝒢) where
  lie := N.lie
  toG := 𝟙 _
  mono_toG := inferInstance
  smul_toG := by simp
  toL := 𝟙 _
  smul_toL := by simp
  zero := N.zero ≫ N.incl
  zero_toG := Category.comp_id _
  zero_toL := Category.comp_id _
  ofL := 𝟙 _
  ofL_toL := Category.comp_id _

/-- The zero orbit `C = {0} ⊂ 𝒩` with `A = 0`. -/
def NilpotentOrbit.zero : NilpotentOrbit N where
  orbit := 𝟙_ (Over X)
  incl := N.zero
  mono_incl := ⟨fun g h _ ↦ toUnit_unique g h⟩
  rep := 𝟙 _
  orbitMap := toUnit 𝒢
  orbitMap_incl := by rw [Category.id_comp, N.smul_zero]
  surjective_orbitMap := by
    have h : (MonObj.one (X := 𝒢) ≫ toUnit 𝒢).left = 𝟙 _ := by
      rw [toUnit_unique (MonObj.one ≫ toUnit 𝒢) (𝟙 _)]; rfl
    have : Surjective ((MonObj.one (X := 𝒢)).left ≫ (toUnit 𝒢).left) := by
      rw [← Over.comp_left, h]; infer_instance
    exact Surjective.of_comp (MonObj.one (X := 𝒢)).left (toUnit 𝒢).left

/-- Every point of `𝒢` fixes `A = 0` of the zero orbit. -/
theorem NilpotentOrbit.zero_fixed {W : Over X} (g : W ⟶ 𝒢) :
    lift g (toUnit W ≫ (zero N).rep ≫ (zero N).incl ≫ N.incl) ≫
      ModObj.smul (M := 𝒢) (X := N.lie) = toUnit W ≫ (zero N).rep ≫ (zero N).incl ≫ N.incl := by
  change lift g (toUnit W ≫ 𝟙 _ ≫ N.zero ≫ N.incl) ≫ _ = toUnit W ≫ 𝟙 _ ≫ N.zero ≫ N.incl
  rw [Category.id_comp]
  exact N.smul_zero_of g

/-- A semistable `𝒢`-bundle with the zero Higgs field is a point of `Nilp^ss(G)`.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
theorem nilpSemistable_zero (D : StabilityDatum q 𝒢) (a : Bun q 𝒢) (h : D.IsSemistable a) :
    ∃ x : NilpSemistable N D, x.fst.obj.toBun = a ∧ x.snd.obj = a :=
  ⟨⟨NilpotentHiggs.zero N a, ⟨a, h⟩, Iso.refl _⟩, rfl, rfl⟩

/-- The bundle of a point of `Nilp^{ss,d}(G)` is semistable: `Nilp^{ss,d}(G) ⊆ Nilp^ss(G)`.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
theorem isSemistable_of_nilpSemistableDeg (D : StabilityDatum q 𝒢)
    (d : {χ : 𝒢 ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℤ)
    (x : NilpSemistableDeg N D d) : D.IsSemistable x.fst.obj.toBun := by
  intro b f hb
  have hx := (x.snd.property.2 b (f ≫ x.iso.hom) hb).2
    { base := b.base, torsor := b.torsor, induced := b.torsor, map := 𝟙 _
      map_proj := Category.id_comp _
      smul_map := by simp } ⟨Iso.refl _⟩
  exact hx b (𝟙 b) hb

/-- The nilpotent Higgs field of a point of `Nilp(G)` has a unique `𝒩`-valued lift.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
theorem NilpotentHiggs.existsUnique_cone (x : NilpotentHiggs q N) :
    ∃! ν : x.obj.toBun.torsor.tot ⟶ N.cone, ν ≫ N.incl = x.obj.sec := by
  obtain ⟨ν, hν⟩ := x.property
  have := N.mono_incl
  exact ⟨ν, hν, fun μ hμ ↦ (cancel_mono N.incl).1 (hμ.trans hν.symm)⟩

/-- `π` sends the zero Higgs field to the zero Higgs field: if `y ≅ π(F, 0)`, then `η̄` vanishes on
`F_P`.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
theorem nilpShatzProjects_zero {P L : Over X} [GrpObj P] [GrpObj L] {NL : NilpotentConeDatum L}
    {iP : P ⟶ 𝒢} [IsMonHom iP] {π : P ⟶ L} [IsMonHom π] (Λ : ParabolicLieDatum N NL iP π)
    {DG : StabilityDatum q 𝒢} {D : StabilityDatum q L}
    {d : {χ : P ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℤ}
    (x : NilpShatz N DG iP D π d)
    (y : NilpSemistableDeg NL D fun χ ↦ letI := χ.2; d ⟨π ≫ χ.1, inferInstance⟩)
    (hxy : NilpShatzProjects Λ x y) (hx : x.fst.obj.sec = toUnit _ ≫ N.zero ≫ N.incl) :
    ∃ (r : Induction q π) (e : (⟨r.base, r.induced⟩ : Bun q L) ≅ y.fst.obj.toBun),
      r.map ≫ Hom.tot e.hom ≫ y.fst.obj.sec = toUnit _ ≫ NL.zero ≫ NL.incl := by
  obtain ⟨r, e₁, e₂, ξ, h₁, h₂⟩ := hxy
  have := Λ.mono_toG
  have hξ : ξ = toUnit _ ≫ Λ.zero := (cancel_mono Λ.toG).1 (by
    rw [h₁, hx, Category.assoc, Λ.zero_toG]
    exact comp_comp_comp_toUnit _ _ _ _)
  exact ⟨r, e₂, by rw [← h₂, hξ, Category.assoc, Λ.zero_toL]⟩

/-- Non-instance: if `𝒩 = {0}` (the cone is terminal), the only nilpotent Higgs field is `0`:
every point of `Nilp(G)` has `η = 0`.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
theorem NilpotentHiggs.sec_eq_zero_of_isTerminal (hN : IsTerminal N.cone)
    (x : NilpotentHiggs q N) : x.obj.sec = toUnit _ ≫ N.zero ≫ N.incl := by
  obtain ⟨ν, hν⟩ := x.property
  rw [← hν, hN.hom_ext ν (toUnit _ ≫ N.zero), Category.assoc]

/-- `π` at `P = L = G` (`iP = π = 𝟙`, the identity Lie datum) is the identity on Higgs fields:
every point `(F_P, F_G, η)` of `Nilp^d_G(G)` is related to a point `y` of `Nilp^{ss,d}(G)` on
`F_P` whose Higgs field is `η` restricted to `F_P`.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
theorem exists_nilpShatzProjects_id (D : StabilityDatum q 𝒢)
    (d : {χ : 𝒢 ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℤ)
    (x : NilpShatz N D (𝟙 𝒢) D (𝟙 𝒢) d) :
    ∃ y, NilpShatzProjects (ParabolicLieDatum.id N) x y ∧
      ∃ e : (⟨x.snd.obj.base, x.snd.obj.torsor⟩ : Bun q 𝒢) ≅ y.fst.obj.toBun,
        Hom.tot e.hom ≫ y.fst.obj.sec = x.snd.obj.map ≫ Hom.tot x.iso.inv ≫ x.fst.obj.sec := by
  have hmap : IsModHom 𝒢 x.snd.obj.map := ⟨by rw [x.snd.obj.smul_map, id_tensorHom]; rfl⟩
  have hsec : IsModHom 𝒢 (x.snd.obj.map ≫ Hom.tot x.iso.inv ≫ x.fst.obj.sec) := ⟨by
    have h₁ := hmap.smul_hom
    have h₂ := (x.iso.inv.isModHom).smul_hom
    have h₃ := x.fst.obj.isModHom.smul_hom
    erw [reassoc_of% h₁, reassoc_of% h₂, h₃]
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    erw [MonoidalLeftAction.actionHomRight_comp_assoc]
    rfl⟩
  have hd : (fun χ : {χ : 𝒢 ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) //
      IsMonHom χ} ↦ letI := χ.2; d ⟨𝟙 𝒢 ≫ χ.1, inferInstance⟩) = d :=
    funext fun χ ↦ congrArg d (Subtype.ext (Category.id_comp χ.1))
  obtain ⟨ν, hν⟩ := x.fst.property
  refine ⟨⟨⟨{ toBun := ⟨x.snd.obj.base, x.snd.obj.torsor⟩
              sec := x.snd.obj.map ≫ Hom.tot x.iso.inv ≫ x.fst.obj.sec
              isModHom := hsec },
            x.snd.obj.map ≫ Hom.tot x.iso.inv ≫ ν, by erw [Category.assoc, Category.assoc, hν]⟩,
          ⟨⟨x.snd.obj.base, x.snd.obj.torsor⟩, by rw [hd]; exact x.snd.property⟩, Iso.refl _⟩,
        ⟨{ base := x.snd.obj.base, torsor := x.snd.obj.torsor, induced := x.snd.obj.torsor
           map := 𝟙 _, map_proj := Category.id_comp _, smul_map := by simp },
          Iso.refl _, Iso.refl _, x.snd.obj.map ≫ Hom.tot x.iso.inv ≫ x.fst.obj.sec, ?_, ?_⟩,
        Iso.refl _, Category.id_comp _⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- A semistable `(F, 0)` lies in `Nilp^ss_{0}(L)` for `C = {0}`.
Catalogue: rt-def-nilp-ss-c-embedding-bun-z. -/
theorem zero_mem_locus_zero (D : StabilityDatum q 𝒢) (a : Bun q 𝒢) (h : D.IsSemistable a) :
    (NilpotentOrbit.zero N).locus D ⟨NilpotentHiggs.zero N a, ⟨a, h⟩, Iso.refl _⟩ :=
  ⟨toUnit _, rfl⟩

/-- Non-instance: the only Higgs field in `Nilp^ss_{0}(L)` is `0`.
Catalogue: rt-def-nilp-ss-c-embedding-bun-z. -/
theorem field_eq_zero_of_mem_locus_zero (D : StabilityDatum q 𝒢) (x : NilpSemistable N D)
    (hx : (NilpotentOrbit.zero N).locus D x) :
    x.fst.obj.sec = toUnit _ ≫ N.zero ≫ N.incl := by
  obtain ⟨ζ, hζ⟩ := hx
  rw [← hζ, toUnit_unique ζ (toUnit _)]
  rfl

/-- Degenerate case `A = 0`: `Z(0) = L`. `L` itself is a centralizer of `0`, and every centralizer
of `0` is all of `L`.
Catalogue: rt-def-nilp-ss-c-embedding-bun-z. -/
theorem centralizer_zero :
    Nonempty (NilpotentOrbit.zero N).Centralizer ∧
      ∀ Z : (NilpotentOrbit.zero N).Centralizer, IsIso Z.incl := by
  refine ⟨⟨?_⟩, fun Z ↦ ?_⟩
  · exact
      { grp := 𝒢
        incl := 𝟙 𝒢
        mono_incl := inferInstance
        mem_iff := fun g ↦
          ⟨fun _ ↦ NilpotentOrbit.zero_fixed N g, fun _ ↦ ⟨g, Category.comp_id g⟩⟩ }
  obtain ⟨s, hs⟩ := (Z.mem_iff (𝟙 𝒢)).2 (NilpotentOrbit.zero_fixed N (𝟙 𝒢))
  have := Z.mono_incl
  have : IsSplitEpi Z.incl := ⟨⟨⟨s, hs⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi Z.incl

/-- On the `Z(A)`-reduction `F_Z` the `C`-valued section `η` is constantly `A` (`F_Z ⊆ η⁻¹(A)`).
Catalogue: rt-def-nilp-ss-c-embedding-bun-z. -/
theorem Reduces.comp_eq_rep {C : NilpotentOrbit N} {D : StabilityDatum q 𝒢} (Z : C.Centralizer)
    (x : (C.locus D).FullSubcategory) (z : Bun q Z.grp) (hxz : Z.Reduces x z) :
    ∃ (r : Induction q Z.incl) (e : (⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ x.obj.fst.obj.toBun)
      (ζ : x.obj.fst.obj.toBun.torsor.tot ⟶ C.orbit),
      ζ ≫ C.incl ≫ N.incl = x.obj.fst.obj.sec ∧ r.map ≫ Hom.tot e.hom ≫ ζ = toUnit _ ≫ C.rep := by
  obtain ⟨ζ, hζ⟩ := x.property
  obtain ⟨r, -, e, h⟩ := hxz
  have := C.mono_incl
  have := N.mono_incl
  refine ⟨r, e, ζ, hζ, (cancel_mono (C.incl ≫ N.incl)).1 ?_⟩
  rw [← hζ] at h
  exact (Category.assoc _ _ _).trans ((congrArg (r.map ≫ ·) (Category.assoc _ _ _)).trans
    (h.trans (Category.assoc _ _ _).symm))

/-- Degenerate: the cone datum of the trivial group `𝟙` over `Spec ℤ`, with `𝔤 = 𝒩 = {0}` a
point and the trivial action. -/
def NilpotentConeDatum.point : NilpotentConeDatum (𝟙_ (Over (Spec (CommRingCat.of ℤ)))) where
  lie := 𝟙_ _
  modObj := { smul := snd _ _, one_smul := toUnit_unique _ _, mul_smul := toUnit_unique _ _ }
  cone := 𝟙_ _
  incl := 𝟙 _
  mono_incl := ⟨fun g h _ ↦ toUnit_unique g h⟩
  zero := 𝟙 _
  smul_zero := toUnit_unique _ _

/-- Degenerate witness: the zero orbit `C = {0}`, `A = 0`, of the trivial group over `Spec ℤ`. -/
def NilpotentOrbit.degenerateZero : NilpotentOrbit NilpotentConeDatum.point :=
  NilpotentOrbit.zero _

/-- Degenerate witness: the centralizer `Z(0) = 𝟙` of `A = 0` in the trivial group over
`Spec ℤ`. -/
def NilpotentOrbit.Centralizer.degenerateZero : NilpotentOrbit.degenerateZero.Centralizer where
  grp := 𝟙_ _
  incl := 𝟙 _
  mono_incl := ⟨fun g h _ ↦ toUnit_unique g h⟩
  mem_iff := fun g ↦
    ⟨fun _ ↦ NilpotentOrbit.zero_fixed _ g, fun _ ↦ ⟨g, Category.comp_id g⟩⟩

end AlgebraicGeometry.Bun


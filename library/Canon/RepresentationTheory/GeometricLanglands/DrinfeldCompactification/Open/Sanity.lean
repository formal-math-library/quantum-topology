import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification.Open

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 ℳ : Over X} [GrpObj 𝒢] [GrpObj ℳ]
  {𝒴 : Over X} [ModObj 𝒢 𝒴] [ModObj ℳ 𝒴] {Y : Over X} {o : Y ⟶ 𝒴}

/-- Every point `w` of `W` has a point of `F ×_W E` over it (torsors are surjective). -/
theorem Scheme.Torsor.exists_pullback_proj {W : Over X} (F : Scheme.Torsor 𝒢 W)
    (E : Scheme.Torsor ℳ W) (w : W.left) :
    ∃ z : (pullback F.proj E.proj).left, (pullback.fst F.proj E.proj ≫ F.proj).left z = w := by
  obtain ⟨g, hg⟩ := F.surjective.surj w
  obtain ⟨m, hm⟩ := E.surjective.surj w
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (Over.forget X).map F.proj) (g := (Over.forget X).map E.proj) g m (hg.trans hm.symm)
  let e := PreservesPullback.iso (Over.forget X) F.proj E.proj
  have he : e.inv ≫ (Over.forget X).map (pullback.fst F.proj E.proj) =
      pullback.fst ((Over.forget X).map F.proj) ((Over.forget X).map E.proj) :=
    PreservesPullback.iso_inv_fst _ _ _
  have h2 : (pullback.fst F.proj E.proj).left (e.inv z) = g := by
    rw [← hz, ← he, Scheme.Hom.comp_apply]; rfl
  refine ⟨e.inv z, ?_⟩
  change F.proj.left ((pullback.fst F.proj E.proj).left (e.inv z)) = w
  rw [h2, hg]

/-- `((1, 0), (0, 1))` lies on `H` for `s = id : ℚ² → ℚ²`. -/
theorem conicalHypersurface_id_mem_one_zero :
    (![1, 0], ![0, 1]) ∈
      (conicalHypersurface (𝟙 (vectorSpace.{0} (k := ℚ) (Fin 2)))).obj (CommAlgCat.of ℚ ℚ) := by
  simp only [conicalHypersurface, Fin.sum_univ_two]
  change (1 : ℚ) * 0 + 0 * 1 = 0
  norm_num

/-- `(0, (0, 1))` lies on `H` for `s = id : ℚ² → ℚ²`. -/
theorem conicalHypersurface_id_mem_zero :
    ((0 : Fin 2 → ℚ), ![0, 1]) ∈
      (conicalHypersurface (𝟙 (vectorSpace.{0} (k := ℚ) (Fin 2)))).obj (CommAlgCat.of ℚ ℚ) := by
  simp only [conicalHypersurface, Fin.sum_univ_two]
  change (0 : ℚ) * 0 + 0 * 1 = 0
  norm_num

/-- `𝒢` acts on `F ×_W V` through its action on `F` (catches a trivial or wrong action on the
`F`-factor, which would make `σ`'s `𝒢`-equivariance vacuous).
Catalogue: rt-con-drinfeld-compactification. -/
theorem Scheme.Torsor.smulPullback_fst {W V : Over X} (F : Scheme.Torsor 𝒢 W) (h : V ⟶ W) :
    F.smulPullback h ≫ pullback.fst F.proj h =
      (𝒢 ◁ pullback.fst F.proj h) ≫ ModObj.smul (M := 𝒢) (X := F.tot) :=
  pullback.lift_fst _ _ _

/-- `σ⁻¹(Y)` meets every nonempty open of every fibre of `F_G ×_W F_M → B`. This rules out a
weaker reading of the genericity condition, under which a whole component of a reducible fibre
could miss `Y`.
Catalogue: rt-con-drinfeld-compactification. -/
theorem GeneralizedReduction.exists_sec_mem_range_of_isOpen {W : Over X} {B : Scheme.{u}}
    {π : W.left ⟶ B} (r : GeneralizedReduction 𝒢 ℳ 𝒴 o W π) (t : B)
    (V : Set {z : (pullback r.bunG.proj r.bunM.proj).left //
      π ((pullback.fst r.bunG.proj r.bunM.proj ≫ r.bunG.proj).left z) = t})
    (hV : IsOpen V) (hne : V.Nonempty) : ∃ z ∈ V, r.sec.left z.1 ∈ Set.range o.left :=
  (r.generic t).inter_open_nonempty V hV hne |>.imp fun _ h ↦ ⟨h.1, h.2⟩

/-- `σ` meets `Y` over the image in `B` of every point of `W` (catches a generic condition that
does not bite, or is inverted).
Catalogue: rt-con-drinfeld-compactification. -/
theorem GeneralizedReduction.exists_sec_mem_range {W : Over X} {B : Scheme.{u}}
    {π : W.left ⟶ B} (r : GeneralizedReduction 𝒢 ℳ 𝒴 o W π) (w : W.left) :
    ∃ z, π ((pullback.fst r.bunG.proj r.bunM.proj ≫ r.bunG.proj).left z) = π w ∧
      r.sec.left z ∈ Set.range o.left := by
  obtain ⟨z, hz⟩ := Scheme.Torsor.exists_pullback_proj r.bunG r.bunM w
  have : Nonempty {z : (pullback r.bunG.proj r.bunM.proj).left //
      π ((pullback.fst r.bunG.proj r.bunM.proj ≫ r.bunG.proj).left z) = π w} :=
    ⟨⟨z, by rw [hz]⟩⟩
  obtain ⟨⟨z', hz'⟩, hY⟩ := (r.generic (π w)).nonempty
  exact ⟨z', hz', hY⟩

/-- If `Y = G/U` is empty, `Bun~_P` has no point over a base `T` with `X_T ≠ ∅` (catches a
generic condition that does not bite, or is inverted).
Catalogue: rt-con-drinfeld-compactification. -/
theorem DrinfeldCompactification.false_of_range_eq_empty
    (a : DrinfeldCompactification p 𝒢 ℳ 𝒴 o) (h : Set.range o.left = ∅)
    (w : ((Over.pullback p).obj a.base).left) : False := by
  obtain ⟨z, -, hz⟩ := a.red.exists_sec_mem_range w
  rw [h] at hz
  exact hz

/-- `σ` meets `Y` over every point `t` of `T` with nonempty fibre `X_t` (catches the generic
condition read on the fibres of `X_T → X` instead of `X_T → T`).
Catalogue: rt-con-drinfeld-compactification. -/
theorem DrinfeldCompactification.exists_sec_mem_range_of_fibre
    (a : DrinfeldCompactification p 𝒢 ℳ 𝒴 o) (t : a.base.left)
    (w : ((Over.pullback p).obj a.base).left) (hw : pullback.fst a.base.hom p w = t) :
    ∃ z, pullback.fst a.base.hom p
        ((pullback.fst a.red.bunG.proj a.red.bunM.proj ≫ a.red.bunG.proj).left z) = t ∧
      a.red.sec.left z ∈ Set.range o.left := by
  subst hw
  exact a.red.exists_sec_mem_range w

/-- If `Y ↪ 𝒴` is onto (`P = G`, `U = 1`), every point of `Bun~_P` is an honest reduction
(catches an empty or over-restrictive honest locus).
Catalogue: rt-con-drinfeld-compactification. -/
theorem DrinfeldCompactification.mem_nondegenerateLocus_of_surjective
    (h : Function.Surjective o.left) (a : DrinfeldCompactification p 𝒢 ℳ 𝒴 o) :
    a ∈ DrinfeldCompactification.nondegenerateLocus :=
  fun _ ↦ h _

/-- A point whose `σ` leaves `Y` somewhere is not in `Bun_{P^-}` (catches the honest locus read
as ⸢meets `Y` somewhere⸣, i.e. the generic condition again).
Catalogue: rt-con-drinfeld-compactification. -/
theorem DrinfeldCompactification.not_mem_nondegenerateLocus
    (a : DrinfeldCompactification p 𝒢 ℳ 𝒴 o) (z : (pullback a.red.bunG.proj a.red.bunM.proj).left)
    (hz : a.red.sec.left z ∉ Set.range o.left) :
    a ∉ DrinfeldCompactification.nondegenerateLocus :=
  fun h ↦ hz (h z)

/-- `Bun_{P^-} ⊂ Bun~_{P^-}` is a substack: a point mapping to an honest one is honest
(catches morphisms that do not carry `σ'` to `σ`).
Catalogue: rt-con-drinfeld-compactification. -/
theorem DrinfeldCompactification.mem_nondegenerateLocus_of_hom
    {a b : DrinfeldCompactification p 𝒢 ℳ 𝒴 o} (f : a ⟶ b)
    (hb : b ∈ DrinfeldCompactification.nondegenerateLocus) :
    a ∈ DrinfeldCompactification.nondegenerateLocus := by
  simp only [DrinfeldCompactification.nondegenerateLocus, Set.mem_ofPred_eq] at hb ⊢
  intro z
  rw [← DrinfeldCompactification.Hom.sec_comm f, Over.comp_left, Scheme.Hom.comp_apply]
  exact hb _

/-- `Bun_B` is the `B`-instance of `Bun~_P` itself (catches `Bun_B` read as the honest,
non-proper stack of `B`-bundles, or any other carrier).
Catalogue: rt-con-drinfeld-compactification-moduli-b-bundles. -/
theorem BorelCompactification.eq_drinfeldCompactification {𝒯 : Over X} [GrpObj 𝒯]
    [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴] :
    BorelCompactification p 𝒢 𝒴 o 𝒯 = DrinfeldCompactification p 𝒢 𝒯 𝒴 o :=
  rfl

/-- A degenerate point of `Bun~_B` is a point of `Bun_B`: `Bun_B` is the compactification
(catches the honest locus only).
Catalogue: rt-con-drinfeld-compactification-moduli-b-bundles. -/
theorem BorelCompactification.nonempty_of_not_mem_nondegenerateLocus {𝒯 : Over X} [GrpObj 𝒯]
    [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴] (a : DrinfeldCompactification p 𝒢 𝒯 𝒴 o)
    (_ : a ∉ DrinfeldCompactification.nondegenerateLocus) :
    Nonempty (BorelCompactification p 𝒢 𝒴 o 𝒯) :=
  ⟨a⟩

/-- With `Y = \overline{G/N}` (`o` onto), every point of `Bun_B` is an honest `B`-reduction
(catches `Bun_B` with an empty or over-restrictive honest locus, e.g. `σ` required to miss `Y`).
Catalogue: rt-con-drinfeld-compactification-moduli-b-bundles. -/
theorem BorelCompactification.mem_nondegenerateLocus_of_surjective {𝒯 : Over X} [GrpObj 𝒯]
    [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴] (h : Function.Surjective o.left)
    (a : BorelCompactification p 𝒢 𝒴 o 𝒯) : a ∈ DrinfeldCompactification.nondegenerateLocus :=
  fun _ ↦ h _

/-- With `Y = ∅`, `Bun_B` has no point over a base `T` with nonempty `X_T` (catches a `Bun_B`
whose generic condition does not bite, i.e. `Bun_B` read as all maps to `\overline{G/N}`).
Catalogue: rt-con-drinfeld-compactification-moduli-b-bundles. -/
theorem BorelCompactification.isEmpty_of_range_eq_empty {𝒯 : Over X} [GrpObj 𝒯]
    [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴] (h : Set.range o.left = ∅)
    (a : BorelCompactification p 𝒢 𝒴 o 𝒯) : IsEmpty ((Over.pullback p).obj a.base).left := by
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨z, -, hz⟩ := a.red.exists_sec_mem_range w
  rw [h] at hz
  exact hz

/-- `Γ_x` is a section of `X_T → T` whose composite to `X` is `x` (catches the graph in the
wrong factor order or of the wrong point).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
theorem graphPoint_fst_snd {T : Over S} (x : T ⟶ Over.mk p) :
    graphPoint p x ≫ pullback.fst T.hom p = 𝟙 T.left ∧
      graphPoint p x ≫ pullback.snd T.hom p = x.left := by
  rw [graphPoint]
  exact ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- No point of the polar open `W` lies on a graph `Γ_x`, `x ∈ Ran(T)` (catches `W` the graphs
themselves, or a `W` allowed to contain the poles).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
theorem DrinfeldCompactification.Polar.not_mem_graph
    (a : DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o) (w : a.dom.left) {x : a.base ⟶ Over.mk p}
    (hx : x ∈ a.pts) : a.incl.left w ∉ Set.range (graphPoint p x) := by
  have h : a.incl.left w ∈ Set.range a.incl.left := ⟨w, rfl⟩
  rw [a.range_incl] at h
  exact fun hw ↦ h (Set.mem_iUnion₂.2 ⟨x, hx, hw⟩)

/-- Every point of `X_T` off the graphs `Γ_{x_i}` lies in the polar open `W` (catches a `W`
smaller than the complement).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
theorem DrinfeldCompactification.Polar.mem_range_incl
    (a : DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o) (v : ((Over.pullback p).obj a.base).left)
    (hv : ∀ x ∈ a.pts, v ∉ Set.range (graphPoint p x)) : v ∈ Set.range a.incl.left := by
  rw [a.range_incl]
  intro hmem
  obtain ⟨x, hx, hvx⟩ := Set.mem_iUnion₂.1 hmem
  exact hv x hx hvx

/-- If `W = X_T`, then `F_G|_W → F_G` is an isomorphism (catches a reduction on `W` whose
`G`-bundle is not the restriction of `F_G`).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
theorem DrinfeldCompactification.Polar.isIso_resG
    (a : DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o) [IsIso a.incl] : IsIso a.resG :=
  a.isPullback_resG.isIso_fst_of_isIso

/-- `Bun~_{P^-,Z}` over `φ ≡ ∅` is empty: a point of `Ran` is nonempty (catches dropping
`pts_nonempty`, and a `Z`-version that is not the fibre product over `Ran`).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
theorem DrinfeldCompactification.PolarOver.isEmpty_of_eq_empty {Z : Over S → Type*}
    {φ : ∀ T, Z T → Finset (T ⟶ Over.mk p)} (hφ : ∀ T z, φ T z = ∅) :
    IsEmpty (DrinfeldCompactification.PolarOver p 𝒢 ℳ 𝒴 o Z φ) :=
  ⟨fun b ↦ b.point.pts_nonempty.ne_empty (b.pts_eq ▸ hφ _ _)⟩

/-- Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
theorem DrinfeldCompactification.Polar.sec_mem_range_of_hom
    {a b : DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o} (f : a ⟶ b)
    (hb : ∀ z, b.red.sec.left z ∈ Set.range o.left) (z : (pullback a.red.bunG.proj
      a.red.bunM.proj).left) : a.red.sec.left z ∈ Set.range o.left := by
  rw [← DrinfeldCompactification.Polar.Hom.sec_comm f, Over.comp_left, Scheme.Hom.comp_apply]
  exact hb _

section Twisted

variable {𝒯 : Over X} [GrpObj 𝒯] [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴]
  {ρω : Scheme.Torsor 𝒯 (Over.mk (𝟙 X))}

/-- A point of `Bun_{N,ρ(ω),Ran}` is an honest `N`-reduction away from its poles (catches a
degenerate `N`-reduction on `W`, i.e. `Bun~_{B,Ran}`).
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
theorem BunNTwistedPolar.sec_mem_range (a : BunNTwistedPolar p 𝒢 𝒴 o 𝒯 ρω)
    (z : (pullback a.red.bunG.proj a.red.bunM.proj).left) :
    a.red.sec.left z ∈ Set.range o.left :=
  a.nondegenerate z

/-- If `G/N` is empty, a point of `Bun_{N,ρ(ω),Ran}` has empty `W = X_T ∖ ⋃ Γ_{x_i}` (catches
a generic condition that does not bite on `W`).
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
theorem BunNTwistedPolar.isEmpty_dom (a : BunNTwistedPolar p 𝒢 𝒴 o 𝒯 ρω)
    (h : Set.range o.left = ∅) : IsEmpty a.dom.left := by
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨z, -, hz⟩ := a.red.exists_sec_mem_range w
  rw [h] at hz
  exact hz

/-- The `T`-bundle of a point of `Bun_{N,ρ(ω),Ran}` is the pullback of `ρ(ω_X)` to `X_T`
(catches an `F_T` left free, merely mapping to `ρ(ω_X)`).
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
theorem BunNTwistedPolar.nonempty_iso_pullback (a : BunNTwistedPolar p 𝒢 𝒴 o 𝒯 ρω) :
    Nonempty (a.bunM.tot ≅ pullback ρω.proj
      (Over.homMk ((Over.pullback p).obj a.base).hom)) :=
  ⟨a.isPullback_toRho.isoPullback⟩

/-- `Bun_{N,ρ(ω),Z}` over `φ ≡ ∅` is empty (catches `Ran` points allowed to be empty).
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
theorem BunNTwistedPolar.PolarOver.isEmpty_of_eq_empty {Z : Over S → Type*}
    {φ : ∀ T, Z T → Finset (T ⟶ Over.mk p)} (hφ : ∀ T z, φ T z = ∅) :
    IsEmpty (BunNTwistedPolar.PolarOver p 𝒢 𝒴 o 𝒯 ρω Z φ) :=
  ⟨fun b ↦ b.point.pts_nonempty.ne_empty (b.pts_eq ▸ hφ _ _)⟩

end Twisted

section HarderNarasimhan

attribute [local instance] Over.grpObjMkPullbackSnd

variable {R : CommRingCat.{u}} {q : X ⟶ Spec R} {ℬ : Over X} [GrpObj ℬ] {i : ℬ ⟶ 𝒢}
  [IsMonHom i] {dom : Set {χ : ℬ ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) //
    IsMonHom χ}} {D : Bun.StabilityDatum q 𝒢}

/-- `Bun_G^{≤θ} ⊆ Bun_G^{≤θ'}` for `θ ≤ θ'` in the dominance order (catches the inequality
reversed).
Catalogue: rt-con-open-substack-bun-g. -/
theorem Bun.harderNarasimhanLE_mono
    {θ θ' : {χ : ℬ ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) //
      IsMonHom χ} → ℚ} (h : ∀ χ ∈ dom, θ χ ≤ θ' χ) {a : Bun q 𝒢}
    (ha : Bun.harderNarasimhanLE i dom D θ a) : Bun.harderNarasimhanLE i dom D θ' a :=
  fun b f hb r hr χ hχ l hl ↦ (ha b f hb r hr χ hχ l hl).trans (h χ hχ)

/-- With no dominant characters the condition is void: `Bun_G^{≤θ} = Bun_G` (catches the bound
imposed on all characters, not only the dominant ones).
Catalogue: rt-con-open-substack-bun-g. -/
theorem Bun.harderNarasimhanLE_empty
    {θ : {χ : ℬ ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) //
      IsMonHom χ} → ℚ} (a : Bun q 𝒢) : Bun.harderNarasimhanLE i ∅ D θ a :=
  fun _ _ _ _ _ χ hχ ↦ absurd hχ (Set.notMem_empty χ)

/-- A bundle with a `B`-reduction at a geometric point with `deg χ_*F_B > ⟨χ, θ⟩` for a dominant
`χ` is not in `Bun_G^{≤θ}` (catches the inequality reversed or the bound not imposed).
Catalogue: rt-con-open-substack-bun-g. -/
theorem Bun.not_harderNarasimhanLE
    {θ : {χ : ℬ ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) //
      IsMonHom χ} → ℚ} {a b : Bun q 𝒢} (f : b ⟶ a) (hb : b.base.left.IsGeometricPoint)
    (r : Bun.Induction q i) (hr : Nonempty ((⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ b))
    (χ : ℬ ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q)) [IsMonHom χ]
    (hχ : ⟨χ, inferInstance⟩ ∈ dom) (l : Bun.Induction q χ)
    (hl : Nonempty ((⟨l.base, l.torsor⟩ : Bun q ℬ) ≅ ⟨r.base, r.torsor⟩))
    (hθ : θ ⟨χ, inferInstance⟩ < (D.deg ⟨l.base, l.induced⟩ : ℚ)) :
    ¬ Bun.harderNarasimhanLE i dom D θ a :=
  fun ha ↦ absurd (ha b f hb r hr _ hχ l hl) (not_le.2 hθ)

end HarderNarasimhan

section Generic

variable {ℬ : Over X} [GrpObj ℬ] {i : ℬ ⟶ 𝒢}

/-- A reduction `E → F` lies over its open `U ↪ W` (catches `E → F` not over `U ↪ W`).
Catalogue: rt-con-open-substack-good. -/
theorem Bun.ReductionOn.range_map_subset {W : Over X} {F : Scheme.Torsor 𝒢 W}
    (r : Bun.ReductionOn i F) : Set.range (r.map ≫ F.proj).left ⊆ Set.range r.incl.left := by
  rw [r.map_proj, Over.comp_left]
  rintro _ ⟨e, rfl⟩
  exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩

/-- A point of `Bun_G^{B-gen}` over a base with nonempty `X_T` has a nonempty open `U` (catches
`U` allowed to miss fibres, e.g. `U = ∅`).
Catalogue: rt-con-open-substack-good. -/
theorem Bun.GenericReduction.nonempty_dom (a : Bun.GenericReduction p i)
    (w : ((Over.pullback p).obj a.base).left) : Nonempty a.red.dom.left := by
  have : Nonempty {v : ((Over.pullback p).obj a.base).left //
      pullback.fst a.base.hom p v = pullback.fst a.base.hom p w} := ⟨⟨w, rfl⟩⟩
  obtain ⟨-, u, -⟩ := (a.dense (pullback.fst a.base.hom p w)).nonempty
  exact ⟨u⟩

/-- `U` meets every nonempty open of every fibre of `X_T → T`. This rules out a weaker reading of
the condition on `U`, under which a whole component of a reducible fibre could miss `U`.
Catalogue: rt-con-open-substack-good. -/
theorem Bun.GenericReduction.exists_mem_range_of_isOpen (a : Bun.GenericReduction p i)
    (t : a.base.left) (V : Set {w : ((Over.pullback p).obj a.base).left //
      pullback.fst a.base.hom p w = t}) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V, w.1 ∈ Set.range a.red.incl.left :=
  (a.dense t).inter_open_nonempty V hV hne |>.imp fun _ h ↦ ⟨h.1, h.2⟩

/-- Restricting `a` to `r` is exactly `a.red.Restricts r` (catches a germ generator that
replaces the reduction by an unrelated one).
Catalogue: rt-con-open-substack-good. -/
theorem Bun.GenericReduction.restricts_mk_iff (a : Bun.GenericReduction p i)
    (r : Bun.ReductionOn i a.bundle)
    (hr : ∀ t : a.base.left, Dense {w : {w : ((Over.pullback p).obj a.base).left //
      pullback.fst a.base.hom p w = t} | w.1 ∈ Set.range r.incl.left}) :
    a.Restricts ⟨a.base, a.bundle, r, hr⟩ ↔ a.red.Restricts r := by
  constructor
  · rintro ⟨r', hr', h', he⟩
    simp only [Bun.GenericReduction.mk.injEq, heq_eq_eq, true_and] at he
    subst he
    exact h'
  · exact fun h ↦ ⟨r, hr, h, rfl⟩

/-- Germ equivalence is symmetric (catches it read as the one-way restriction relation).
Catalogue: rt-con-open-substack-good. -/
theorem Bun.GenericReduction.GermEquiv.symm' {a a' : Bun.GenericReduction p i}
    (h : Bun.GenericReduction.GermEquiv a a') : Bun.GenericReduction.GermEquiv a' a :=
  Relation.EqvGen.symm _ _ h

/-- If `U` already contains the graphs of `y`, the point is good at `y` (catches `U'` required
to avoid `y`).
Catalogue: rt-con-open-substack-good. -/
theorem Bun.GenericReduction.isGoodAt_of_subset (a : Bun.GenericReduction p i)
    (y : Finset (a.base ⟶ Over.mk p))
    (h : ∀ x ∈ y, Set.range (graphPoint p x) ⊆ Set.range a.red.incl.left) : a.IsGoodAt y :=
  ⟨a.red, h, 𝟙 _, 𝟙 _, Category.id_comp _, inferInstance, IsPullback.id_horiz _,
    Category.id_comp _⟩

/-- The good locus shrinks as `y` grows: good at `y` implies good at any `y' ⊆ y`.
Catalogue: rt-con-open-substack-good. -/
theorem Bun.GenericReduction.IsGoodAt.mono {a : Bun.GenericReduction p i}
    {y y' : Finset (a.base ⟶ Over.mk p)} (h : a.IsGoodAt y) (hy : y' ⊆ y) : a.IsGoodAt y' := by
  obtain ⟨r, hr, rest⟩ := h
  exact ⟨r, fun x hx ↦ hr x (hy hx), rest⟩

/-- Goodness passes to a restriction to a smaller open dense in every fibre, the generator of
`GermEquiv`, so it descends to germs (catches restriction read in the wrong direction).
Catalogue: rt-con-open-substack-good. -/
theorem Bun.GenericReduction.IsGoodAt.restrict {a : Bun.GenericReduction p i}
    {r : Bun.ReductionOn i a.bundle}
    (hr : ∀ t : a.base.left, Dense {w : {w : ((Over.pullback p).obj a.base).left //
      pullback.fst a.base.hom p w = t} | w.1 ∈ Set.range r.incl.left})
    (hra : a.red.Restricts r) {y : Finset (a.base ⟶ Over.mk p)} (h : a.IsGoodAt y) :
    (⟨a.base, a.bundle, r, hr⟩ : Bun.GenericReduction p i).IsGoodAt y := by
  obtain ⟨R, hR, e, f, he, hf, hpb, hfm⟩ := h
  obtain ⟨e', f', he', hf', hpb', hfm'⟩ := hra
  exact ⟨R, hR, e' ≫ e, f' ≫ f, by rw [Category.assoc, he, he'], inferInstance,
    hpb'.paste_horiz hpb, by rw [Category.assoc, hfm, hfm']⟩

end Generic

namespace Drinfeld

open Laumon

variable {T : Over S} {ω : X.CharacterLineBundles ℤ} {n : ℕ}

/-- `Q^μ` is read on the underlying point of `Q̄^{μ,x}`: a marked point is in `Q^μ` iff it is
in `Q^{μ,x}` (catches `Q^μ` read as the untwisted full-flag locus, forgetting `x`).
Catalogue: rt-con-open-substack-q. -/
theorem DrinfeldQ.Marked.saturatedLocus_iff {m : ℕ} {μ : Fin m → Fin n → ℤ}
    {hμ : ∀ j i, 0 ≤ partialWeight μ j i} (q : DrinfeldQ.Marked p T ω n μ hμ) :
    DrinfeldQ.Marked.saturatedLocus q ↔ DrinfeldQ.Twisted.saturatedLocus q.pts q.point :=
  Iff.rfl

/-- With no marked points (`μ` empty), `Q^{μ,x}` is the locus where every `κ_i^*` is onto. This
rules out the degenerate reading in which the locus would be all of `Q̄^μ`.
Catalogue: rt-con-open-substack-q. -/
theorem DrinfeldQ.Twisted.saturatedLocus_zero_iff {μ : Fin 0 → Fin n → ℤ}
    {hμ : ∀ j i, 0 ≤ partialWeight μ j i} {x : Fin 0 → (T ⟶ Over.mk p)}
    (q : DrinfeldQ.Twisted p T ω n μ hμ x) :
    DrinfeldQ.Twisted.saturatedLocus x q ↔ ∀ i hi hk (V : (family p T).Opens), IsAffineOpen V →
      Submodule.span Γ(family p T, V) (Set.range ((q.kappa i hi hk).app V)) = ⊤ := by
  simp only [DrinfeldQ.Twisted.saturatedLocus, Finset.univ_eq_empty, Finset.prod_empty,
    Ideal.one_eq_top, Submodule.top_smul]

/-- With no marked points, `Q^{μ,x}` lies in the full-flag locus `Q̃` (catches the same).
Catalogue: rt-con-open-substack-q. -/
theorem DrinfeldQ.Twisted.fullFlagLocus_of_saturatedLocus {μ : Fin 0 → Fin n → ℤ}
    {hμ : ∀ j i, 0 ≤ partialWeight μ j i} {x : Fin 0 → (T ⟶ Over.mk p)}
    (q : DrinfeldQ.Twisted p T ω n μ hμ x) (h : DrinfeldQ.Twisted.saturatedLocus x q) :
    DrinfeldQ.fullFlagLocus q.toPluckerData :=
  fun i hi hn V hV ↦ (saturatedLocus_zero_iff q).1 h i hi hn.le V hV

/-- For `GL_1` there is no flag to be genuine: `Q̃ = Q`, and `s_1` may still vanish (catches
`s_n` also required maximal, which forces `D = 0`).
Catalogue: rt-con-open-substack-q-q-divisor-map-q-d-q-d. -/
theorem DrinfeldQ.fullFlagLocus_one (q : DrinfeldQ p T ω 1) : DrinfeldQ.fullFlagLocus q :=
  fun _ _ hn ↦ absurd hn (by omega)

/-- `Q^D` for the empty divisor (`I_D = O`) is the locus where `κ_n^*` is onto, `s_n` an iso
(catches `τ` read off `s_1` or another `s_i` instead of `s_n`).
Catalogue: rt-con-open-substack-q-q-divisor-map-q-d-q-d. -/
theorem DrinfeldQ.divisorFibre_top_iff (hn : 0 < n) (q : DrinfeldQ p T ω n) :
    DrinfeldQ.divisorFibre ⊤ hn q ↔ ∀ V : (family p T).affineOpens,
      Submodule.span Γ(family p T, V) (Set.range ((q.kappa n hn le_rfl).app V)) = ⊤ := by
  simp only [DrinfeldQ.divisorFibre, IsCutOut, Scheme.IdealSheafData.ideal_top, Pi.top_apply,
    Submodule.top_smul]

end Drinfeld

section ZeroSection

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] {U : CommAlgCat.{u} k ⥤ Type u}
  {s : U ⟶ vectorSpace ι}

/-- The zero section is removed: over a nonzero `R`, no point of `H′` has `φ = 0` (catches
`H′ = 𝓗`, the zero section kept).
Catalogue: rt-con-open-substack-h-complement-zero-section. -/
theorem conicalHypersurfaceAwayFromZero_ne_zero (R : CommAlgCat.{u} k) [Nontrivial R]
    (x : (conicalHypersurfaceAwayFromZero s).toFunctor.obj R) : x.1.1.1 ≠ 0 := by
  intro h
  have h2 : Ideal.span (Set.range x.1.1.1) = ⊤ := x.2
  rw [h] at h2
  have hle : Ideal.span (Set.range (0 : ι → R)) ≤ ⊥ :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun _ ↦ by
      simp only [Submodule.bot_coe, Pi.zero_apply, Set.mem_singleton_iff])
  rw [h2, top_le_iff] at hle
  exact top_ne_bot hle.symm

/-- For `V = 0` (`ι` empty), `H′` has no point over a nonzero `R`: `𝓗` is its zero section
(catches the same).
Catalogue: rt-con-open-substack-h-complement-zero-section. -/
theorem isEmpty_conicalHypersurfaceAwayFromZero [IsEmpty ι] (R : CommAlgCat.{u} k)
    [Nontrivial R] : IsEmpty ((conicalHypersurfaceAwayFromZero s).toFunctor.obj R) :=
  ⟨fun x ↦ conicalHypersurfaceAwayFromZero_ne_zero R x (funext isEmptyElim)⟩

/-- A point of `H′` lies on the hypersurface `⟨φ, s(u)⟩ = 0`: `H′` is a subfunctor of `H`
(catches the equation dropped, `H′` read as `(V* ∖ 0) × U`).
Catalogue: rt-con-open-substack-h-complement-zero-section. -/
theorem conicalHypersurfaceAwayFromZero_sum_eq_zero (R : CommAlgCat.{u} k)
    (x : (conicalHypersurfaceAwayFromZero s).toFunctor.obj R) :
    ∑ i, x.1.1.1 i * s.app R x.1.1.2 i = 0 :=
  x.1.2

/-- `H′` is stable under the conical `𝔾_m`-action of `𝓗 = H/𝔾_m`, so it presents the open
`H′/𝔾_m ⊆ 𝓗` (catches a condition on `φ` that is not conical, e.g. `φ_1 = 1`).
Catalogue: rt-con-open-substack-h-complement-zero-section. -/
theorem conicalHypersurfaceAwayFromZero_smul_mem {R : CommAlgCat.{u} k} (t : Rˣ)
    {x : (conicalHypersurface s).toFunctor.obj R}
    (hx : x ∈ (conicalHypersurfaceAwayFromZero s).obj R) :
    (conicalHypersurfaceAction s).smul t x ∈ (conicalHypersurfaceAwayFromZero s).obj R := by
  have hx' : Ideal.span (Set.range x.1.1) = ⊤ := hx
  change Ideal.span (Set.range fun i ↦ (t : R) * x.1.1 i) = ⊤
  rw [eq_top_iff, ← hx', Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have e : x.1.1 i = ((t⁻¹ : Rˣ) : R) * ((t : R) * x.1.1 i) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- At `s = id : ℚ² → ℚ²` over `R = ℚ`: `((1, 0), (0, 1)) ∈ H′`, while `(0, (0, 1)) ∈ H` is on
the zero section and not in `H′` (catches the zero section kept, or `H′` empty).
Catalogue: rt-con-open-substack-h-complement-zero-section. -/
theorem conicalHypersurfaceAwayFromZero_rat :
    (⟨(![1, 0], ![0, 1]), conicalHypersurface_id_mem_one_zero⟩ : (conicalHypersurface
        (𝟙 (vectorSpace.{0} (k := ℚ) (Fin 2)))).toFunctor.obj (CommAlgCat.of ℚ ℚ)) ∈
      (conicalHypersurfaceAwayFromZero (𝟙 _)).obj _ ∧
    (⟨(0, ![0, 1]), conicalHypersurface_id_mem_zero⟩ : (conicalHypersurface
        (𝟙 (vectorSpace.{0} (k := ℚ) (Fin 2)))).toFunctor.obj (CommAlgCat.of ℚ ℚ)) ∉
      (conicalHypersurfaceAwayFromZero (𝟙 _)).obj _ := by
  refine ⟨Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) (by
    simp only [Fin.isValue, Matrix.cons_val_zero, isUnit_iff_ne_zero, ne_eq, one_ne_zero,
      not_false_eq_true]), fun h ↦ ?_⟩
  exact conicalHypersurfaceAwayFromZero_ne_zero (s := 𝟙 _) (CommAlgCat.of ℚ ℚ) ⟨_, h⟩ rfl

end ZeroSection

end AlgebraicGeometry

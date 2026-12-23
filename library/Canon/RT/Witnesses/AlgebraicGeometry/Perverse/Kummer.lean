import Canon.AlgebraicGeometry.Perverse.Kummer
import Canon.AlgebraicGeometry.Perverse.Kummer.Sanity
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.NumberTheory.Padics.PadicIntegers

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Kummer

/-- The structure map `𝔽₃ → Γ(𝔾_{m,𝔽₃}, 𝒪) = 𝔽₃[T, T⁻¹]`. -/
def baseMap : ZMod 3 →+* Γ(KummerSanity.gm, ⊤) :=
  (Scheme.ΓSpecIso KummerSanity.gmRing).inv.hom.comp LaurentPolynomial.C

/-- `T` as a unit of `Γ(𝔾_{m,𝔽₃}, 𝒪)`. -/
def unitT : Γ(KummerSanity.gm, ⊤)ˣ := KummerSanity.isUnit_coordT.unit

/-- The Lang torsor of `𝔾_{m,𝔽₃}`: the Kummer covering `S² = T` of `𝔾_m`, with
`J(𝔽₃) = 𝔽₃^× = μ₂(𝔽₃)` acting by `S ↦ ζ S` through `𝔽₃ → Γ(𝔾_m, 𝒪)` (Laumon, Exemple (1.1.3)
/ Remarque (1.1.3.7): for `J = 𝔾_{m,𝔽_q}` the Lang isogeny is `x ↦ x^{q-1}`, with `𝔽_q^×` acting
by translation).
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def langTorsorGm : Scheme.GroupActionOver (rootsOfUnity 2 (ZMod 3)) KummerSanity.gm :=
  (KummerSanity.gm.kummerAction (fun _ : PUnit.{1} => KummerSanity.coordT) 2).res
    ((Pi.constMonoidHom PUnit.{1} _).comp (restrictRootsOfUnity baseMap 2))

/-- The total space of `langTorsorGm` is `𝔾_m` and its projection is the Lang isogeny
`L(x) = x⁻¹ Frob(x)` of `𝔾_{m,𝔽₃}` (built from Mathlib's `frobenius`). -/
theorem langTorsorGm_iso_lang :
    ∃ e : langTorsorGm.P ≅ KummerSanity.gm,
      e.hom ≫ Spec.map KummerSanity.langGmRingHom = langTorsorGm.π :=
  KummerSanity.kummerCovering_two_iso_lang PUnit.{1}

/-- `-1 ∈ μ₂(𝔽₃) = 𝔽₃^×`, the generator. -/
def negOneF3 : rootsOfUnity 2 (ZMod 3) :=
  ⟨-1, (mem_rootsOfUnity _ _).2 (by decide)⟩

/-- Evaluation at `T = 1`, the point `1 ∈ 𝔾_m(𝔽₃)`. -/
def evalOne : LaurentPolynomial (ZMod 3) →+* ZMod 3 :=
  LaurentPolynomial.eval₂ (RingHom.id _) 1

/-- The point `1 : Spec 𝔽₃ ⟶ 𝔾_m`. -/
def pointOne : Spec (CommRingCat.of (ZMod 3)) ⟶ KummerSanity.gm :=
  Spec.map (CommRingCat.ofHom evalOne)

/-- `pointOne` pulls `T` back to `1`. -/
theorem pointOne_appTop_coordT : pointOne.appTop KummerSanity.coordT = 1 := by
  apply (Scheme.ΓSpecIso (CommRingCat.of (ZMod 3))).commRingCatIsoToRingEquiv.injective
  change (pointOne.appTop ≫ (Scheme.ΓSpecIso _).hom) KummerSanity.coordT =
    (Scheme.ΓSpecIso _).hom 1
  rw [pointOne, Scheme.ΓSpecIso_naturality, map_one, KummerSanity.coordT]
  simp [evalOne]

/-- The point `(T, S) = (1, 1)` of the Kummer covering `S² = T` over `𝔽₃`. -/
def kummerPoint : Spec (CommRingCat.of (ZMod 3)) ⟶
    KummerSanity.gm.kummerCovering (fun _ : PUnit.{1} => KummerSanity.coordT) 2 :=
  pullback.lift pointOne (AffineSpace.homOfVector pointOne fun _ => 1) (by
    apply AffineSpace.hom_ext
    · simp [Scheme.kummerPowerMap]
    · intro i
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord, Scheme.kummerPowerMap,
        AffineSpace.homOfVector_appTop_coord, map_pow, AffineSpace.homOfVector_appTop_coord,
        one_pow]
      exact pointOne_appTop_coordT)

/-- The coordinate `S` of `X_2` pulls back to `1` along `kummerPoint`. -/
theorem kummerPoint_appTop_coordinate : kummerPoint.appTop
    (KummerSanity.gm.kummerCoordinate (fun _ : PUnit.{1} => KummerSanity.coordT) 2
      PUnit.unit) = 1 := by
  rw [Scheme.kummerCoordinate, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  change (kummerPoint ≫ pullback.snd _ _).appTop _ = 1
  rw [kummerPoint, pullback.lift_snd, AffineSpace.homOfVector_appTop_coord]

/-- The action is faithful: `-1 ∈ 𝔽₃^×` does not act as the identity on the Lang torsor. -/
theorem langTorsorGm_act_ne_id : langTorsorGm.act negOneF3 ≠ 𝟙 _ := by
  intro h
  have h' : (KummerSanity.gm.kummerAction (fun _ : PUnit.{1} => KummerSanity.coordT) 2).act
      ((Pi.constMonoidHom PUnit.{1} _).comp (restrictRootsOfUnity baseMap 2) negOneF3) =
        𝟙 _ := h
  have e1 : ((KummerSanity.gm.kummerAction (fun _ : PUnit.{1} => KummerSanity.coordT) 2).act
      ((Pi.constMonoidHom PUnit.{1} _).comp (restrictRootsOfUnity baseMap 2) negOneF3)).appTop
      (KummerSanity.gm.kummerCoordinate (fun _ : PUnit.{1} => KummerSanity.coordT) 2
        PUnit.unit) =
      KummerSanity.gm.kummerCoordinate (fun _ : PUnit.{1} => KummerSanity.coordT) 2
        PUnit.unit := by
    rw [h']
    rfl
  rw [Scheme.kummerAction_act_coordinate] at e1
  have e := congrArg kummerPoint.appTop e1
  rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    kummerPoint_appTop_coordinate, mul_one] at e
  have hπ : kummerPoint ≫
      KummerSanity.gm.kummerCoveringπ (fun _ : PUnit.{1} => KummerSanity.coordT) 2 = pointOne :=
    pullback.lift_fst _ _ _
  have hneg : (((Pi.constMonoidHom PUnit.{1} _).comp (restrictRootsOfUnity baseMap 2) negOneF3)
      PUnit.unit : Γ(KummerSanity.gm, ⊤)ˣ) = -1 := by
    apply Units.ext
    simp [restrictRootsOfUnity_coe_apply, negOneF3]
  rw [hπ, hneg, Units.val_neg, Units.val_one, map_neg, map_one] at e
  have e2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (ZMod 3))).hom e
  rw [map_neg, map_one] at e2
  exact absurd e2 (by decide)

universe u

section Levels

variable {k : Type*} [CommRing k] {S : Set ℕ} {O : Type u} [CommRing O] (ϖ : O)

/-- The levels of a character `χ = ψ ∘ pr_N` of `lim_{N ∈ S} μ_N(k)` that factors through one
finite level `N ∈ S`: `N_m = N` and `χ_m = ψ mod ϖ^{m+1}` for every `m`. -/
def levelsOfFinite (N : S) (ψ : rootsOfUnity (N : ℕ) k →* Oˣ) :
    Scheme.KummerCharacterLevels k S ϖ (ψ.comp (Scheme.kummerLevelProj k S N)) where
  order _ := N
  level m := (Units.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ (m + 1)})).toMonoidHom).comp ψ
  level_comp _ _ := rfl

end Levels

section Adic

variable {O : Type u} [CommRing O] {ϖ : O}

variable (ϖ) in
/-- The reduction `O/ϖ^{m+2} → O/ϖ^{m+1}`. -/
def red (m : ℕ) : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)} →+* O ⧸ Ideal.span {ϖ ^ (m + 1)} :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow ϖ (Nat.le_succ _)))

theorem red_mk (m : ℕ) (o : O) : red ϖ m (Ideal.Quotient.mk _ o) = Ideal.Quotient.mk _ o := rfl

/-- An odd map commutes with multiplication by `±1`. -/
theorem odd_mul_sign {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (e₁ : O →+* R₁)
    (e₂ : O →+* R₂) (s : R₁ → R₂) (hs : ∀ x, s (-x) = -s x) {c : O} (hc : c = 1 ∨ c = -1)
    (x : R₁) : s (e₁ c * x) = e₂ c * s x := by
  rcases hc with rfl | rfl <;> simp [hs]

variable (h2 : IsUnit (2 : O))

/-- An odd section `x ↦ (σ x - σ (-x)) / 2` of the reduction `O/ϖ^{m+2} → O/ϖ^{m+1}`. -/
def oddLift (m : ℕ) (x : O ⧸ Ideal.span {ϖ ^ (m + 1)}) : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)} :=
  Ideal.Quotient.mk _ ((h2.unit⁻¹ : Oˣ) * (Function.surjInv Ideal.Quotient.mk_surjective x -
    Function.surjInv Ideal.Quotient.mk_surjective (-x)))

theorem oddLift_neg (m : ℕ) (x : O ⧸ Ideal.span {ϖ ^ (m + 1)}) :
    oddLift (ϖ := ϖ) h2 m (-x) = -oddLift h2 m x := by
  rw [oddLift, oddLift, neg_neg, ← map_neg, ← mul_neg, neg_sub]

theorem red_oddLift (m : ℕ) (x : O ⧸ Ideal.span {ϖ ^ (m + 1)}) :
    red ϖ m (oddLift h2 m x) = x := by
  rw [oddLift, red_mk, map_mul, map_sub, Function.surjInv_eq Ideal.Quotient.mk_surjective x,
    Function.surjInv_eq Ideal.Quotient.mk_surjective (-x), sub_neg_eq_add,
    ← two_mul, ← mul_assoc, ← map_ofNat (Ideal.Quotient.mk _) 2, ← map_mul,
    IsUnit.val_inv_mul, map_one, one_mul]

open Classical in
/-- A choice of `v / ϖ^{m+1}` for `v` in the kernel of the reduction (`0` elsewhere). -/
def divChoice (m : ℕ) (v : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)}) :
    O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)} :=
  if h : ∃ o, Ideal.Quotient.mk _ (ϖ ^ (m + 1) * o) = v then Ideal.Quotient.mk _ h.choose else 0

theorem exists_of_red_eq_zero (m : ℕ) (v : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)})
    (hv : red ϖ m v = 0) : ∃ o, Ideal.Quotient.mk _ (ϖ ^ (m + 1) * o) = v := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [red_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hv
  obtain ⟨a, rfl⟩ := hv
  exact ⟨a, by rw [mul_comm]⟩

theorem mul_divChoice (m : ℕ) (v : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)}) (hv : red ϖ m v = 0) :
    Ideal.Quotient.mk _ (ϖ ^ (m + 1)) * divChoice m v = v := by
  have h := exists_of_red_eq_zero m v hv
  rw [divChoice, dif_pos h, ← map_mul]
  exact h.choose_spec

/-- The odd division `v ↦ (δ v - δ (-v)) / 2` by `ϖ^{m+1}` on the kernel of the reduction. -/
def oddDiv (m : ℕ) (v : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)}) : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)} :=
  Ideal.Quotient.mk _ ((h2.unit⁻¹ : Oˣ) : O) * (divChoice m v - divChoice m (-v))

theorem oddDiv_neg (m : ℕ) (v : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)}) :
    oddDiv (ϖ := ϖ) h2 m (-v) = -oddDiv h2 m v := by
  rw [oddDiv, oddDiv, neg_neg, ← mul_neg, neg_sub]

theorem mul_oddDiv (m : ℕ) (v : O ⧸ Ideal.span {ϖ ^ (m + 1 + 1)}) (hv : red ϖ m v = 0) :
    Ideal.Quotient.mk _ (ϖ ^ (m + 1)) * oddDiv h2 m v = v := by
  have hv' : red ϖ m (-v) = 0 := by rw [map_neg, hv, neg_zero]
  rw [oddDiv, mul_left_comm, mul_sub, mul_divChoice m v hv, mul_divChoice m (-v) hv',
    sub_neg_eq_add, ← two_mul, ← mul_assoc, ← map_ofNat (Ideal.Quotient.mk _) 2, ← map_mul,
    IsUnit.val_inv_mul, map_one, one_mul]

theorem coe_sign {c : Oˣ} (hc : c = 1 ∨ c = -1) : (c : O) = 1 ∨ (c : O) = -1 := by
  rcases hc with rfl | rfl
  · exact Or.inl Units.val_one
  · exact Or.inr (by rw [Units.val_neg, Units.val_one])

variable {X : Scheme.{u}} {k : Type*} [CommRing k] {S : Set ℕ} (φ : k →+* Γ(X, ⊤)) {N : S}
  {ψ : rootsOfUnity (N : ℕ) k →* Oˣ} (t : Γ(X, ⊤)ˣ)

variable (ϖ ψ) in
/-- The presheaf of level `m` of `K_χ`, `χ = ψ ∘ pr_N`: Laumon's level presheaf
`kummerLevelPresheaf` for the levels `levelsOfFinite`. -/
def levelPresheaf (m : ℕ) : X.Etaleᵒᵖ ⥤ ModuleCat.{u} O :=
  X.kummerLevelPresheaf φ t (levelsOfFinite ϖ N ψ) m

/-- The Kummer covering `T^N = t` of `X` with `μ_N(k)` acting through `φ`. -/
abbrev kumT : Scheme.GroupActionOver (rootsOfUnity (N : ℕ) k) X :=
  (X.kummerAction (fun _ : PUnit.{u + 1} => (t : Γ(X, ⊤))) (N : ℕ)).res
    ((Pi.constMonoidHom PUnit.{u + 1} _).comp (restrictRootsOfUnity φ (N : ℕ)))

variable (ϖ ψ) in
/-- The character whose isotypic sections are those of `levelPresheaf ϖ ψ φ t m`. -/
abbrev charM (m : ℕ) : rootsOfUnity (N : ℕ) k →* (O ⧸ Ideal.span {ϖ ^ (m + 1)})ˣ :=
  ((levelsOfFinite ϖ N ψ).level m)⁻¹

/-- The equivariance coefficient of the sections of `levelPresheaf` is `ψ mod ϖ^{m+1}`. -/
theorem charM_coeff (m : ℕ) (a : rootsOfUnity (N : ℕ) k) :
    (((charM ϖ ψ m a)⁻¹ : (O ⧸ Ideal.span {ϖ ^ (m + 1)})ˣ) : O ⧸ Ideal.span {ϖ ^ (m + 1)}) =
      Ideal.Quotient.mk _ (ψ a : O) := by
  simp only [charM]
  rfl

variable (hψ : ∀ a, ψ a = 1 ∨ ψ a = -1)

include hψ in
/-- An odd map of coefficients `O/ϖ^{m+1} → O/ϖ^{j+1}` maps sections of the level-`m` Kummer
presheaf to sections of the level-`j` one. -/
def mapSections {m j : ℕ} (e : O ⧸ Ideal.span {ϖ ^ (m + 1)} → O ⧸ Ideal.span {ϖ ^ (j + 1)})
    (he : ∀ x, e (-x) = -e x) (U : X.Etale)
    (f : (kumT φ t).isotypicSections (charM ϖ ψ m) U) :
    (kumT φ t).isotypicSections (charM ϖ ψ j) U :=
  ⟨f.1.map e, fun a y => by
    have hf : f.1 ((kumT φ t).actBaseChange U a y) = _ * f.1 y := f.2 a y
    change e (f.1 ((kumT φ t).actBaseChange U a y)) = _ * e (f.1 y)
    rw [hf, charM_coeff, charM_coeff]
    exact odd_mul_sign _ _ e he (coe_sign (hψ _)) _⟩

/-- The reduction of sections, `O`-linearly. -/
def transitionLinear (m : ℕ) (U : X.Etaleᵒᵖ) :
    (levelPresheaf ϖ φ ψ t (m + 1)).obj U →ₗ[O] (levelPresheaf ϖ φ ψ t m).obj U where
  toFun := mapSections φ t hψ (red ϖ m) (fun x => map_neg _ x) U.unop
  map_add' _ _ := Subtype.ext (LocallyConstant.ext fun _ => map_add (red ϖ m) _ _)
  map_smul' _ _ := Subtype.ext (LocallyConstant.ext fun _ => map_mul (red ϖ m) _ _)

/-- The transition map `F_{m+1} ⟶ F_m` of presheaves: reduction `O/ϖ^{m+2} → O/ϖ^{m+1}` of the
values of sections. -/
def transitionPresheaf (m : ℕ) : levelPresheaf ϖ φ ψ t (m + 1) ⟶ levelPresheaf ϖ φ ψ t m where
  app U := ConcreteCategory.ofHom (C := ModuleCat.{u} O)
    (X := (levelPresheaf ϖ φ ψ t (m + 1)).obj U) (Y := (levelPresheaf ϖ φ ψ t m).obj U)
    (transitionLinear φ t hψ m U)
  naturality _ _ _ := rfl

/-- The value at `y` of a section of `levelPresheaf ϖ φ ψ t m` over `U`. -/
def secVal {m : ℕ} {U : X.Etaleᵒᵖ} (x : (levelPresheaf ϖ φ ψ t m).obj U) :
    LocallyConstant (pullback (kumT (N := N) φ t).π U.unop.hom : Scheme.{u})
      (O ⧸ Ideal.span {ϖ ^ (m + 1)}) :=
  (show (kumT (N := N) φ t).isotypicSections (charM ϖ ψ m) U.unop from x).1

/-- `ϖ^{m+1}` followed by the reduction is zero on the presheaves. -/
theorem smul_transitionPresheaf (m : ℕ) :
    ((ϖ ^ (m + 1)) • 𝟙 (levelPresheaf ϖ φ ψ t (m + 1))) ≫ transitionPresheaf φ t hψ m = 0 := by
  refine NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  apply Subtype.ext
  apply LocallyConstant.ext
  intro y
  change red ϖ m (Ideal.Quotient.mk _ (ϖ ^ (m + 1)) * secVal φ t x y) = 0
  rw [map_mul, red_mk, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    zero_mul]

/-- The short complex `F_{m+1}(U) → F_{m+1}(U) → F_m(U)` (`ϖ^{m+1}`, reduction) at `U`. -/
abbrev levelComplex (m : ℕ) (U : X.Etaleᵒᵖ) : ShortComplex (ModuleCat.{u} O) :=
  ShortComplex.mk _ _ ((CokernelCofork.ofπ (transitionPresheaf (ϖ := ϖ) φ t hψ m)
    (smul_transitionPresheaf (ϖ := ϖ) φ t hψ m)).map_condition ((evaluation _ _).obj U))

include h2 in
/-- Exactness at `U`: a section of level `m + 1` reducing to `0` is `ϖ^{m+1}` times a section
(divide its values by `ϖ^{m+1}` with the odd `oddDiv`). -/
theorem levelComplex_exact (m : ℕ) (U : X.Etaleᵒᵖ) : (levelComplex (ϖ := ϖ) φ t hψ m U).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  refine ⟨mapSections φ t hψ (oddDiv h2 m) (oddDiv_neg h2 m) U.unop x, ?_⟩
  have hx' : ∀ y, red ϖ m (secVal φ t x y) = 0 := fun y =>
    congrArg (fun z : (levelPresheaf ϖ φ ψ t m).obj U => secVal φ t z y) hx
  apply Subtype.ext
  apply LocallyConstant.ext
  intro y
  exact mul_oddDiv h2 m _ (hx' y)

include h2 in
/-- The reduction of sections is onto at `U` (lift values by the odd section `oddLift`). -/
theorem levelComplex_epi (m : ℕ) (U : X.Etaleᵒᵖ) : Epi (levelComplex (ϖ := ϖ) φ t hψ m U).g := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  exact ⟨mapSections φ t hψ (oddLift h2 m) (oddLift_neg h2 m) U.unop x,
    Subtype.ext (LocallyConstant.ext fun _ => red_oddLift h2 m _)⟩

/-- On presheaves, `F_m` is the cokernel of `ϖ^{m+1}` on `F_{m+1}`. -/
def isColimitPresheaf (m : ℕ) : IsColimit (CokernelCofork.ofπ (transitionPresheaf (ϖ := ϖ) φ t hψ m)
    (smul_transitionPresheaf (ϖ := ϖ) φ t hψ m)) :=
  evaluationJointlyReflectsColimits _ fun U =>
    (CokernelCofork.isColimitMapCoconeEquiv _ ((evaluation _ _).obj U)).symm
      (haveI := levelComplex_epi (ϖ := ϖ) h2 φ t hψ m U
      (levelComplex_exact (ϖ := ϖ) h2 φ t hψ m U).gIsCokernel)

end Adic

section Sheafify

variable {C : Type*} [Category C] (J : GrothendieckTopology C) {O : Type u} [CommRing O]
  [HasWeakSheafify J (ModuleCat.{u} O)]

/-- Sheafification commutes with the scalar action of `O`. -/
theorem presheafToSheaf_map_smul (P : Cᵒᵖ ⥤ ModuleCat.{u} O) (c : O) :
    (presheafToSheaf J (ModuleCat.{u} O)).map (c • 𝟙 P) =
      ObjectProperty.homMk (c • 𝟙 ((presheafToSheaf J (ModuleCat.{u} O)).obj P).obj) := by
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext J _ _ ((presheafToSheaf J (ModuleCat.{u} O)).obj P).property
  change toSheafify J _ ≫ sheafifyMap J (c • 𝟙 P) = _
  rw [← toSheafify_naturality, Linear.smul_comp, Category.id_comp, ObjectProperty.homMk_hom]
  change _ = toSheafify J _ ≫ (c • 𝟙 (sheafify J P))
  rw [Linear.comp_smul, Category.comp_id]

omit [CommRing O] [HasWeakSheafify J (ModuleCat.{u} O)] in
/-- A cokernel cofork stays colimit when its first map is replaced by an equal one. -/
theorem nonempty_isColimit_of_eq {A : Type*} [Category A] [HasZeroMorphisms A]
    {P Q R : A} {f f' : P ⟶ Q} (e : f = f') {p : Q ⟶ R} (hw : f ≫ p = 0) (hw' : f' ≫ p = 0)
    (h : IsColimit (CokernelCofork.ofπ p hw)) :
    Nonempty (IsColimit (CokernelCofork.ofπ p hw')) := by
  subst e
  exact ⟨h⟩

end Sheafify

section AdicSheaf

variable {X : Scheme.{u}} {k : Type*} [CommRing k] {S : Set ℕ} {O : Type u} [CommRing O] (ϖ : O)
  (h2 : IsUnit (2 : O)) (φ : k →+* Γ(X, ⊤)) {N : S} {ψ : rootsOfUnity (N : ℕ) k →* Oˣ}
  (t : Γ(X, ⊤)ˣ) (hψ : ∀ a, ψ a = 1 ∨ ψ a = -1)

/-- The `ϖ`-adic system of the Kummer presheaves of `χ = ψ ∘ pr_N`, sheafified: level `m` is
`kummerLevelSheaf φ t (levelsOfFinite ϖ N ψ) m`, the transition is the sheafified reduction. -/
def adicSheafOfSign : AdicSheaf X.smallEtaleTopology O ϖ where
  level m := (presheafToSheaf _ _).obj (levelPresheaf ϖ φ ψ t m)
  transition m := (presheafToSheaf _ _).map (transitionPresheaf φ t hψ m)
  w m := by
    rw [← presheafToSheaf_map_smul, ← Functor.map_comp, smul_transitionPresheaf, Functor.map_zero]
  isCokernel m := (nonempty_isColimit_of_eq (presheafToSheaf_map_smul _ _ _)
    ((CokernelCofork.ofπ _ (smul_transitionPresheaf φ t hψ m)).map_condition _) _
    (CokernelCofork.mapIsColimit _ (isColimitPresheaf (ϖ := ϖ) h2 φ t hψ m)
      (presheafToSheaf _ _))).some

/-- Laumon's `K_χ(t)` for a `±1`-valued character `χ = ψ ∘ pr_N` of `lim_{N ∈ S} μ_N(k)` (`2`
invertible in `O`): the adic sheaf `adicSheafOfSign`, whose levels are the Kummer sheaves. -/
def adicKummerSheafOfSign : Scheme.AdicKummerSheaf φ t (levelsOfFinite ϖ N ψ) :=
  ⟨adicSheafOfSign ϖ h2 φ t hψ, fun _ => Iso.refl _⟩

end AdicSheaf

section Model

/-- `5` is prime (for `ℤ₅`). -/
instance fact_prime_five_nat : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `S = I(𝔽₃) = {N | N ∣ q - 1 = 2}`: the orders `N` with `μ_N ⊂ 𝔽₃`. -/
def orders : Set ℕ := {N | N ∣ 2}

/-- The level `N = q - 1 = 2` of `S`. -/
def orderTwo : orders := ⟨2, dvd_refl 2⟩

/-- The quadratic character of `𝔽₃^×`: `1 ↦ 1`, `-1 ↦ -1`. -/
def sign3 : (ZMod 3)ˣ →* ℤˣ where
  toFun u := if (u : ZMod 3) = 1 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

/-- Laumon's `χ` at level `2`: the quadratic character of `μ₂(𝔽₃) = 𝔽₃^×` with values in
`ℤ₅^×` (`ℓ = 5 ≠ p = 3`). -/
def psi3 : rootsOfUnity (orderTwo : ℕ) (ZMod 3) →* ℤ_[5]ˣ :=
  (Units.map (Int.castRingHom ℤ_[5]).toMonoidHom).comp
    (sign3.comp (rootsOfUnity (orderTwo : ℕ) (ZMod 3)).subtype)

/-- `χ` takes the values `±1`. -/
theorem psi3_sign (a : rootsOfUnity (orderTwo : ℕ) (ZMod 3)) : psi3 a = 1 ∨ psi3 a = -1 := by
  have key : ∀ u : ℤˣ, Units.map (Int.castRingHom ℤ_[5]).toMonoidHom u = 1 ∨
      Units.map (Int.castRingHom ℤ_[5]).toMonoidHom u = -1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (Units.ext (by simp))
  exact key _

/-- `2` is a unit of `ℤ₅`. -/
theorem isUnit_two_padicInt : IsUnit (2 : ℤ_[5]) := by
  rw [PadicInt.isUnit_iff]
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 2)).2 (by decide)

/-- Laumon's continuous character `χ = ψ ∘ pr₂` of `lim_{N ∣ 2} μ_N(𝔽₃) = 𝔽₃^×`. -/
def chi3 : rootsOfUnityLimitOn (ZMod 3) orders →* ℤ_[5]ˣ :=
  psi3.comp (Scheme.kummerLevelProj (ZMod 3) orders orderTwo)

/-- The compatible system `(1, -1)` of `lim_{N ∣ 2} μ_N(𝔽₃)`: the generator `-1` of `𝔽₃^×`. -/
def negOneLimit : rootsOfUnityLimitOn (ZMod 3) orders :=
  ⟨fun N => if (N : ℕ) = 2 then -1 else 1, fun ⟨n, hn⟩ ⟨m, hm⟩ => by
    rcases (Nat.dvd_prime Nat.prime_two).1 hn with rfl | rfl <;>
      rcases (Nat.dvd_prime Nat.prime_two).1 hm with rfl | rfl <;> norm_num⟩

/-- `χ` is the nontrivial character: `χ(-1) = -1`. -/
theorem chi3_negOneLimit : chi3 negOneLimit = -1 := by
  have h3 : sign3 (-1) = -1 := by decide
  change Units.map (Int.castRingHom ℤ_[5]).toMonoidHom
    (sign3 (if (2 : ℕ) = 2 then -1 else 1)) = -1
  rw [if_pos rfl, h3]
  exact Units.ext (by simp)

/-- `χ ≠ 1`. -/
theorem chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have e := congrArg (fun u : ℤ_[5]ˣ => ((u : ℤ_[5]) : ℚ_[5]))
    ((chi3_negOneLimit.symm.trans (congrArg (fun f => f negOneLimit) h)))
  norm_num at e

/-- The finite levels of Laumon's quadratic character `χ` of `𝔽₃^×` with values in `ℤ₅`
(`ϖ = 5`, `k = 𝔽₃`, `S = I(𝔽₃)`): `N_m = 2` and `χ_m = χ mod 5^{m+1}` (Laumon, Remarque
(1.1.3.7)); `χ` is nontrivial (`chi3_ne_one`).
Catalogue: rt-def-kummer-sheaf. -/
def kummerLevelsGm : Scheme.KummerCharacterLevels (ZMod 3) orders (5 : ℤ_[5]) chi3 :=
  levelsOfFinite 5 orderTwo psi3

/-- Laumon's Kummer sheaf `K_χ` on `𝔾_{m,𝔽₃}` (`t = T`) for the quadratic character `χ` of
`𝔽₃^×`, with `ℤ₅`-coefficients: the `5`-adic sheaf whose level `m` is the Kummer sheaf of the
covering `S² = T` for `χ mod 5^{m+1}` (Laumon, Remarque (1.1.3.7)).
Catalogue: rt-def-kummer-sheaf. -/
def adicKummerGm : Scheme.AdicKummerSheaf baseMap unitT kummerLevelsGm :=
  adicKummerSheafOfSign 5 isUnit_two_padicInt baseMap unitT psi3_sign

end Model

end RT.Witnesses.AlgebraicGeometry.Perverse.Kummer

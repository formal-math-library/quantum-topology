import Canon.RepresentationTheory.GeometricLanglands.LocSys.Lisse
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.PEmpty
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian

universe w v u u₁ v₁

open CategoryTheory Limits Opposite

noncomputable section

namespace LocSysLisseSanity

section LeftCompletion

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : Triangulated.TStructure C) (A : ObjectProperty C)

/-- Stage `n` of a tower of the left completion lies in `C^{≥-n}` (cohomological indexing).
Catalogue: rt-con-qlisse-left-completion-indlisse. -/
theorem isGE_obj (T : t.LeftCompletionTower A) (n : ℕ) : t.IsGE (T.obj n) (-(n : ℤ)) := by
  have := t.isGE_truncGE_obj (T.obj (n + 1)) (-(n : ℤ)) (-(n : ℤ)) le_rfl
  exact t.isGE_of_iso (T.iso n) _

/-- Every object `F` of a truncation-stable `A` gives a point of its left completion, the Postnikov
tower `(τ^{≥-n} F)_n` (the functor `A → lim_n A^{≥-n}`).
Catalogue: rt-con-qlisse-left-completion-indlisse. -/
theorem exists_tower_truncGE [IsTriangulated C]
    (hA : ∀ (a : ℤ) (F : C), A F → A ((t.truncGE a).obj F)) (F : C) (hF : A F) :
    ∃ T : t.LeftCompletionTower A, ∀ n, T.obj n = (t.truncGE (-(n : ℤ))).obj F := by
  refine ⟨⟨fun n => (t.truncGE (-(n : ℤ))).obj F, fun n => hA _ _ hF, fun n => ?_⟩, fun _ => rfl⟩
  haveI := t.isIso_truncGE_map_truncGEπ_app (-(n : ℤ)) (-((n + 1 : ℕ) : ℤ)) (by push_cast; omega) F
  exact (asIso ((t.truncGE (-(n : ℤ))).map ((t.truncGEπ (-((n + 1 : ℕ) : ℤ))).app F))).symm

/-- Degenerate case: the left completion of the empty subcategory `⊥` has no objects.
Catalogue: rt-con-qlisse-left-completion-indlisse. -/
theorem isEmpty_leftCompletionTower_bot : IsEmpty (t.LeftCompletionTower ⊥) :=
  ⟨fun T => T.mem 0⟩

end LeftCompletion

section PostnikovZ

attribute [local instance] HasDerivedCategory.standard

/-- The canonical t-structure on the derived category `D(ℤ-Mod)`. -/
abbrev tZ : Triangulated.TStructure (DerivedCategory (ModuleCat.{0} ℤ)) :=
  DerivedCategory.TStructure.t

/-- The complex `F = ℤ ⊕ ℤ[2]` (`ℤ` in degrees `0` and `-2`) of `D(ℤ-Mod)`. -/
abbrev complexZ : DerivedCategory (ModuleCat.{0} ℤ) :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⊞
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) (-2)).obj (ModuleCat.of ℤ ℤ)

/-- The Postnikov tower `(τ^{≥-n} F)_n` of `F = ℤ ⊕ ℤ[2]`, a point of the left completion
`lim_n D(ℤ)^{≥-n}` of `D(ℤ-Mod)` for its canonical t-structure (the functor `D → lim_n D^{≥-n}`
of AGKRRV §0.5.4, applied to `F`); stages `n = 0, 1` are `ℤ`, stages `n ≥ 2` are `F`.
See more: agkrrv-restricted-variation, §0.5.4, unnumbered. -/
def postnikovTowerZ : tZ.LeftCompletionTower ⊤ where
  obj n := (tZ.truncGE (-(n : ℤ))).obj complexZ
  mem _ := trivial
  iso n :=
    haveI := tZ.isIso_truncGE_map_truncGEπ_app (-(n : ℤ)) (-((n + 1 : ℕ) : ℤ))
      (by push_cast; omega) complexZ
    (asIso ((tZ.truncGE (-(n : ℤ))).map ((tZ.truncGEπ (-((n + 1 : ℕ) : ℤ))).app complexZ))).symm

end PostnikovZ

section IndLisse

open AlgebraicGeometry

/-- `L` left adjoint to an additive, coproduct-preserving `R` carries compact objects to
compact objects. -/
private theorem isHomCoproductCompact_of_adjunction {C D : Type*} [Category.{v} C]
    [Preadditive C] [Category.{v} D] [Preadditive D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
    [R.Additive] (hR : ∀ J : Type v, PreservesColimitsOfShape (Discrete J) R) {F : D}
    (hF : IsHomCoproductCompact F) : IsHomCoproductCompact (L.obj F) := by
  classical
  intro ι _ Y _
  have := hR ι
  have : HasColimit (Discrete.functor Y ⋙ R) :=
    HasColimit.mk ⟨_, isColimitOfPreserves R (colimit.isColimit (Discrete.functor Y))⟩
  have : HasCoproduct fun i => R.obj (Y i) :=
    hasColimit_of_iso (Discrete.compNatIsoDiscrete Y R).symm
  let eW : ∀ W : C, (L.obj F ⟶ W) ≃+ (F ⟶ R.obj W) := fun W =>
    { adj.homEquiv _ _ with
      map_add' := fun a b => by
        simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, Functor.map_add,
          Preadditive.comp_add] }
  let A := DFinsupp.mapRange.addEquiv fun i => eW (Y i)
  let σ := sigmaComparison R Y
  have hσ : Function.Bijective fun g : F ⟶ ∐ fun i => R.obj (Y i) => g ≫ σ :=
    ⟨fun a b h => by
      simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using
        congrArg (· ≫ inv σ) h,
    fun g => ⟨g ≫ inv σ, by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩
  have hA : ∀ i (g : L.obj F ⟶ Y i), A (DirectSum.of _ i g) = DirectSum.of _ i (eW (Y i) g) :=
    fun i g => DFinsupp.mapRange_single (hf := fun i => (eW (Y i)).map_zero)
  have key : ∀ x, eW (∐ Y) ((DirectSum.toAddMonoid fun i =>
      Preadditive.rightComp (L.obj F) (Sigma.ι Y i)) x) =
      (DirectSum.toAddMonoid fun i => Preadditive.rightComp F
        (Sigma.ι (fun i => R.obj (Y i)) i)) (A x) ≫ σ := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero, zero_comp]
    | of i g =>
      rw [hA, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      simp only [Preadditive.rightComp, AddMonoidHom.mk'_apply, AddEquiv.coe_mk,
        Adjunction.homEquiv_unit, Functor.comp_obj, Functor.map_comp, Category.assoc,
        ι_comp_sigmaComparison, eW, σ]
    | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
  have hcomp : Function.Bijective ((eW (∐ Y)) ∘ (DirectSum.toAddMonoid fun i =>
      Preadditive.rightComp (L.obj F) (Sigma.ι Y i))) := by
    rw [show (eW (∐ Y)) ∘ (DirectSum.toAddMonoid fun i =>
        Preadditive.rightComp (L.obj F) (Sigma.ι Y i)) =
        (fun g => g ≫ σ) ∘ (DirectSum.toAddMonoid fun i => Preadditive.rightComp F
          (Sigma.ι (fun i => R.obj (Y i)) i)) ∘ A from funext key]
    exact hσ.comp ((hF ι (fun i => R.obj (Y i))).comp A.bijective)
  exact (Function.Bijective.of_comp_iff' (eW (∐ Y)).bijective _).1 hcomp

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k) (X : Over (Spec (.of k)))
  [∀ J : Type v, HasColimitsOfShape (Discrete J) (P.Shv X)]

/-- Non-instance: an object with a singular-support point off the zero section is not lisse.
Catalogue: rt-def-indlisse-ind-completion-lisse. -/
theorem not_lisse_of_singSupp (F : P.Shv X)
    (h : ∃ ξ ∈ P.singSupp F, ξ ∉ ComplementaryLemmas.CotangentVector.zeroSection X) :
    ¬ P.lisse X F := fun hF => by
  obtain ⟨ξ, hξ, hξ'⟩ := h
  exact hξ' (hF.2 hξ)

/-- `Lisse(X)` is closed under the shifts `[n]`: the shift autoequivalence preserves compactness
and `SingSupp(F[n]) = SingSupp(F)`. Rules out a `Lisse(X)` cut out in one degree (its heart).
Catalogue: rt-def-indlisse-ind-completion-lisse. -/
theorem lisse_shift {F : P.Shv X} (hF : P.lisse X F) (n : ℤ) : P.lisse X (F⟦n⟧) :=
  haveI : (shiftEquiv (P.Shv X) n).inverse.Additive :=
    inferInstanceAs (shiftFunctor (P.Shv X) (-n)).Additive
  ⟨isHomCoproductCompact_of_adjunction (shiftEquiv (P.Shv X) n).toAdjunction
      (fun _ => inferInstance) hF.1,
    (P.singSupp_shift F n).symm ▸ hF.2⟩

/-- `Lisse(X) ⊆ IndLisse(X)`: the generators are in the ind-completion.
Catalogue: rt-def-indlisse-ind-completion-lisse. -/
theorem lisse_le_indLisse : P.lisse X ≤ P.indLisse X :=
  le_sInf fun _ hQ => hQ.1

/-- `IndLisse(X)` is closed under arbitrary coproducts (`Lisse(X)`, of compact objects, is not).
Catalogue: rt-def-indlisse-ind-completion-lisse. -/
theorem indLisse_isClosedUnderCoproducts (J : Type v) :
    (P.indLisse X).IsClosedUnderColimitsOfShape (Discrete J) :=
  ⟨fun Y hY => (le_sInf fun Q hQ Z (hZ : Z = Y) => by
    have := hQ.2.2.2 J
    exact hZ ▸ ObjectProperty.IsClosedUnderColimitsOfShape.colimitsOfShape_le Q (Discrete J) Y
      (ObjectProperty.colimitsOfShape_monotone (Discrete J) (sInf_le hQ) Y hY) :
    (· = Y) ≤ P.indLisse X) Y rfl⟩

/-- `IndLisse(X)` is closed under the shifts `[n]`.
Catalogue: rt-def-indlisse-ind-completion-lisse. -/
theorem indLisse_shift {F : P.Shv X} (hF : P.indLisse X F) (n : ℤ) : P.indLisse X (F⟦n⟧) :=
  (le_sInf fun Q hQ Y (hY : Y = F⟦n⟧) => by
    have := hQ.2.2.1
    exact hY ▸ ObjectProperty.le_shift Q n F (sInf_le hQ F hF) : (· = F⟦n⟧) ≤ P.indLisse X) _ rfl

/-- Degenerate case: every zero object of `Shv(X)` lies in `IndLisse(X)`.
Catalogue: rt-def-indlisse-ind-completion-lisse. -/
theorem zero_mem_indLisse {Z : P.Shv X} (hZ : IsZero Z) : P.indLisse X Z :=
  (le_sInf fun Q hQ Y (hY : Y = Z) => by
    have := hQ.2.1
    have := hQ.2.2.1
    exact hY ▸ ObjectProperty.prop_of_isZero Q hZ : (· = Z) ≤ P.indLisse X) Z rfl

end IndLisse

section SelfDual

/-- The duality `Hom_ℤ(-, ℤ)` on `ℤ`-modules. -/
abbrev dualZ : (ModuleCat.{0} ℤ)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  (linearYoneda ℤ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

/-- The complex `M` concentrated in degree `j`. -/
abbrev singleZ (j : ℤ) (M : ModuleCat.{0} ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj M

/-- A biproduct of zero modules is zero. -/
private theorem isZero_biprod' {A B : ModuleCat.{0} ℤ} [HasBinaryBiproduct A B] (hA : IsZero A)
    (hB : IsZero B) : IsZero (A ⊞ B) :=
  (IsZero.iff_id_eq_zero _).2 (biprod.hom_ext _ _ (hA.eq_of_tgt _ _) (hB.eq_of_tgt _ _))

/-- A summand of a zero biproduct is zero. -/
private theorem isZero_right_of_biprod {A B : ModuleCat.{0} ℤ} [HasBinaryBiproduct A B]
    (h : IsZero (A ⊞ B)) : IsZero B :=
  (IsZero.iff_id_eq_zero _).2
    (by rw [← biprod.inr_snd (X := A) (Y := B), h.eq_of_tgt biprod.inr 0, zero_comp])

/-- `Hom_ℤ(ℤ/2, ℤ) = 0`. -/
private theorem isZero_dualZ_zmod2 : IsZero (dualZ.obj (op (ModuleCat.of ℤ (ZMod 2)))) := by
  let _ : Subsingleton (dualZ.obj (op (ModuleCat.of ℤ (ZMod 2)))) := by
    change Subsingleton (ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ ℤ)
    refine ⟨fun f g => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    have h2 : (2 : ℤ) • x = 0 := by fin_cases x <;> rfl
    have key : ∀ φ : ZMod 2 →ₗ[ℤ] ℤ, φ x = 0 := fun φ => by
      have h := congrArg φ h2
      rw [map_smul, map_zero, smul_eq_mul] at h
      omega
    exact (key f.hom).trans (key g.hom).symm
  exact ModuleCat.isZero_of_subsingleton _

/-- For `C = ℤ/2` in degree `0` (whose dual `Hom(ℤ/2, ℤ)` vanishes), `V^1 = C^2 ⊕ (C^0)^∨ = 0`:
`V^1` sees `C^∨` through `C^∨[-1]`, not `C`.
Catalogue: rt-con-self-dual-complex-v-c-1-c-1-computing-cohomology-m-local-sys. -/
theorem selfDualDouble_X_one_isZero :
    IsZero (((singleZ 0 (ModuleCat.of ℤ (ZMod 2))).selfDualDouble dualZ).X 1) := by
  refine IsZero.of_iso (isZero_biprod' ?_ ?_) (HomologicalComplex.biprodXIso _ _ 1)
  · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ)
      (ModuleCat.of ℤ (ZMod 2)) (1 + 1) (by decide)
  · exact IsZero.of_iso isZero_dualZ_zmod2 (dualZ.mapIso (HomologicalComplex.singleObjXIsoOfEq
      (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2)) (-(1 + -1)) (by norm_num)).op).symm

/-- For `C = ℤ` in degree `2` (the top degree of the source's `C`), `V^{-1} ⊇ (C^2)^∨ = ℤ`
is nonzero: `(C^∨)^n = D(C^{-n})` reindexes by `n ↦ -n`.
Catalogue: rt-con-self-dual-complex-v-c-1-c-1-computing-cohomology-m-local-sys. -/
theorem selfDualDouble_X_neg_one_ne_zero :
    ¬ IsZero (((singleZ 2 (ModuleCat.of ℤ ℤ)).selfDualDouble dualZ).X (-1)) := fun h => by
  have hAB := IsZero.of_iso h (HomologicalComplex.biprodXIso _ _ (-1)).symm
  have hB := isZero_right_of_biprod hAB
  have hD := IsZero.of_iso hB (dualZ.mapIso (HomologicalComplex.singleObjXIsoOfEq
      (ComplexShape.up ℤ) 2 (ModuleCat.of ℤ ℤ) (-(-1 + -1)) (by norm_num)).op)
  have hs := ModuleCat.isZero_iff_subsingleton.1 hD
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ))
    (@Subsingleton.elim _ hs (𝟙 (ModuleCat.of ℤ ℤ)) (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ))
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero, LinearMap.zero_apply,
    one_ne_zero] at h1

end SelfDual

section Discs

open AlgebraicGeometry

variable {I S : Type w} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace S]
  (ι : EmbeddedDiscs I S)

/-- The boundary circles `∂ι_I` lie in `Σ ∖ ι_I` (the gluing locus of `Loc_X̌` from the discs and
the complement). Catalogue: rt-con-i-fold-spectral-series-via-disc-correspondence. -/
theorem boundary_mem_complement (i : I) (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    ι.toFun (i, z) ∈ ι.complement := by
  rintro ⟨p, hp, heq⟩
  have hp' : ‖((i, z).2 : ℂ)‖ < 1 := ι.isEmbedding.injective heq ▸ hp
  simp only at hp'
  linarith

/-- The centres `x_i` are not in `Σ ∖ ι_I`: `π` evaluates inside the discs.
Catalogue: rt-con-i-fold-spectral-series-via-disc-correspondence. -/
theorem center_not_mem_complement (i : I) : ι.center i ∉ ι.complement :=
  fun h => h ⟨(i, ⟨0, Metric.mem_closedBall_self zero_le_one⟩),
    by simp only [Set.mem_ofPred_eq, norm_zero, zero_lt_one], rfl⟩

/-- Degenerate case: with no discs (`I = ∅`), `Σ ∖ ι_I = Σ`.
Catalogue: rt-con-i-fold-spectral-series-via-disc-correspondence. -/
theorem complement_of_isEmpty [IsEmpty I] : ι.complement = Set.univ := by
  simp only [EmbeddedDiscs.complement, Set.eq_empty_of_isEmpty, Set.image_empty,
    Set.isEmpty_coe_sort, Set.compl_empty]

variable {C : Type u₁} [Category.{v₁} C] (G : C ⥤ GrpCat.{v}) (X : C ⥤ Type v)
  [∀ c, MulAction (G.obj c) (X.obj c)]
  (hX : ∀ {c c' : C} (f : c ⟶ c') (g : G.obj c) (x : X.obj c),
    X.map f (g • x) = (G.map f).hom g • X.map f x)

/-- `q_ι ∘ i_ι : Loc_X̌ → Loc_Ǧ` is the forgetful map: the correspondence lies over `Loc_Ǧ`.
Catalogue: rt-con-i-fold-spectral-series-via-disc-correspondence. -/
theorem toComplement_fst :
    ι.toComplement G X hX ≫ pullback.fst _ _ = twistedBettiLocalSystemsToBetti G X hX S :=
  pullback.lift_fst _ _ _

/-- A functor between functor categories out of an empty category is an isomorphism in
`Cat` (each has one object, the empty functor, and one morphism). -/
private theorem isIso_toCatHom_of_isEmpty (J : Type w) [Category.{w} J] [IsEmpty J]
    {D D' : Type u} [Category.{v} D] [Category.{v} D'] (Φ : (J ⥤ D) ⥤ (J ⥤ D')) :
    IsIso Φ.toCatHom := by
  have hF : ∀ {E : Type u} [Category.{v} E] (F F' : J ⥤ E), F = F' := fun F F' =>
    CategoryTheory.Functor.ext (fun x => isEmptyElim x) (fun x => isEmptyElim x)
  refine ⟨((Functor.const _).obj (functorOfIsEmpty J D)).toCatHom, ?_, ?_⟩ <;>
  · refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun F => hF _ _) fun F F' α => ?_)
    apply NatTrans.ext
    funext x
    exact isEmptyElim x

/-- Degenerate case: `Loc_Ǧ(S, X̌ on ∅) ≅ Loc_Ǧ(S)`, by the first projection (a section over the
empty set is no datum); a relative stack with the legs swapped or the wrong restriction is not.
Catalogue: rt-con-i-fold-spectral-series-via-disc-correspondence. -/
theorem relative_empty :
    Nonempty (relativeBettiLocalSystems G X hX S ∅ ≅ bettiLocalSystems G S) := by
  have : IsEmpty (FundamentalGroupoid (∅ : Set S)) := ⟨fun x => x.as.2⟩
  have : ∀ c, IsIso ((twistedBettiLocalSystemsToBetti G X hX (∅ : Set S)).app c) :=
    fun c => isIso_toCatHom_of_isEmpty _ _
  have : IsIso (twistedBettiLocalSystemsToBetti G X hX (∅ : Set S)) :=
    NatIso.isIso_of_isIso_app _
  exact ⟨@asIso _ _ _ _ _ (pullback_fst_iso_of_right_iso _ _)⟩

/-- The map `(i, z) ↦ z + 3i` on two copies of the closed unit disc. -/
def twoDiscsFun (p : Fin 2 × Metric.closedBall (0 : ℂ) 1) : ℂ :=
  (p.2 : ℂ) + 3 * ((p.1 : ℕ) : ℂ)

/-- `(i, z) ↦ z + 3i` is injective (the discs of radius `1` at `0` and `3` are
disjoint). -/
theorem twoDiscsFun_injective : Function.Injective twoDiscsFun := by
  rintro ⟨i, z, hz⟩ ⟨j, w, hw⟩ h
  simp only [twoDiscsFun] at h
  rw [Metric.mem_closedBall, dist_zero_right] at hz hw
  have hij : i = j := by
    by_contra hne
    have hd : ‖z - w‖ = 3 := by
      have : z - w = 3 * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)) := by linear_combination h
      rw [this]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · simp only [Nat.cast_zero, Nat.cast_one, sub_zero, mul_one, Complex.norm_ofNat]
      · simp only [Nat.cast_zero, Nat.cast_one, zero_sub, mul_neg, mul_one, norm_neg,
          Complex.norm_ofNat]
      · exact absurd rfl hne
    have := norm_sub_le z w
    linarith
  subst hij
  have : z = w := by linear_combination h
  subst this
  rfl

/-- Two disjoint closed unit discs in `ℂ`, centred at `0` and `3`: `ι_I` for `I = {0, 1}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, proof of Proposition 18.3.2, unnumbered, prose.
-/
def twoDiscs : EmbeddedDiscs (Fin 2) ℂ where
  toFun := twoDiscsFun
  isEmbedding := by
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (Continuous.isClosedEmbedding (by unfold twoDiscsFun; fun_prop)
      twoDiscsFun_injective).isEmbedding

end Discs

end LocSysLisseSanity

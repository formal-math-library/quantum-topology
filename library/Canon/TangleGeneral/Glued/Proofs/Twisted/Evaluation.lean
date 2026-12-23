import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Canon.TangleGeneral.Glued.Proofs.Discs
import Canon.TangleGeneral.Glued.Proofs.Twisted.Glue

/-!
# Evaluation of glued twisted sections

Values form a fibration `V` over `L`, in any way twisted, and caps a fibration over `R`, with a
trivial fibration of their part over the common part `S` onto the values there.  When `L` and `R`
cover a simplicial set in which a vertex of `L` is anodyne, a section of values with a section of
caps over it amounts to a point of the fibre at that vertex: both fibrations glue to one over the
whole, whose sections are the values at the vertex.

## Main definitions

* `TangleGeneral.Glued.sectionEval`: the value of a section at a vertex, in the fibre.

## Main results

* `TangleGeneral.Glued.rlp_twistedEval`
* `TangleGeneral.Glued.isWeakEquivalence_twistedEval`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {B V A : SSet.{0}}

/-- The family of a family of sections lies over the identity. -/
theorem uncurry_sectionSpaceι_comp (ε : V ⟶ B) (φ : A ⟶ sectionSpace ε) :
    uncurry (φ ≫ sectionSpaceι ε) ≫ ε = fst B A := by
  rw [← uncurry_natural_right, Category.assoc, sectionSpaceι_map, SSet.comp_const,
    ← toUnit_idPoint, uncurry_natural_left, idPoint, uncurry_curry, whiskerLeft_fst]

/-- A family over the identity is a family of sections. -/
theorem exists_section_of_family (ε : V ⟶ B) (F : B ⊗ A ⟶ V) (h : F ≫ ε = fst B A) :
    ∃ φ : A ⟶ sectionSpace ε, uncurry (φ ≫ sectionSpaceι ε) = F := by
  refine ⟨pullback.lift (curry F) (toUnit A) ?_, ?_⟩
  · refine uncurry_injective ?_
    rw [uncurry_natural_right, uncurry_curry, h, uncurry_natural_left, idPoint, uncurry_curry,
      whiskerLeft_fst]
  · refine (congrArg uncurry (pullback.lift_fst _ _ _)).trans ?_
    exact uncurry_curry F

/-- **The value of a section at a vertex**, in the fibre over the vertex. -/
def sectionEval (ε : V ⟶ B) (x : B _⦋0⦌) :
    sectionSpace ε ⟶ pullback ε (SSet.const (X := Δ[0]) x) :=
  pullback.lift (sectionSpaceι ε ≫ SSet.evalAt V x) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [SSet.comp_const, comp_evalAt, Category.assoc,
      show uncurry (sectionSpaceι ε) = uncurry (𝟙 _ ≫ sectionSpaceι ε) from by
        rw [Category.id_comp], uncurry_sectionSpaceι_comp, lift_fst])

/-- The value at a vertex is the family at it. -/
theorem comp_sectionEval_fst (ε : V ⟶ B) (x : B _⦋0⦌) (φ : A ⟶ sectionSpace ε) :
    φ ≫ sectionEval ε x ≫ pullback.fst _ _ =
      lift (SSet.const x) (𝟙 A) ≫ uncurry (φ ≫ sectionSpaceι ε) := by
  rw [sectionEval, pullback.lift_fst, ← Category.assoc, comp_evalAt]

variable {P W R' : SSet.{0}} {L R S : P.Subcomplex} {ε : V ⟶ (L : SSet.{0})}
  {ρ : R' ⟶ (R : SSet.{0})} {π : W ⟶ (S : SSet.{0})} {b : W ⟶ R'}

/-- A trivial fibration onto the values over a part is one onto those over its image. -/
private theorem rlp_lift_toRange {B V W S : SSet.{0}} {ε : V ⟶ B} (a : S ⟶ B) [Mono a]
    {π : W ⟶ S} (e : W ⟶ V) (he : e ≫ ε = π ≫ a)
    (hfib : (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.lift e π he))
    (he' : e ≫ ε = (π ≫ SSet.Subcomplex.toRange a) ≫ (SSet.Subcomplex.range a).ι) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.lift e _ he') := by
  let S' := SSet.Subcomplex.range a
  let κ : pullback ε a ⟶ pullback ε S'.ι :=
    pullback.map ε a ε S'.ι (𝟙 V) (SSet.Subcomplex.toRange a) (𝟙 _) (by simp) (by simp [S'])
  rw [show pullback.lift e _ he' = pullback.lift e π he ≫ κ by
    apply pullback.hom_ext
    · simp only [κ, pullback.map]
      rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.comp_id]
    · simp only [κ, pullback.map]
      rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]]
  have : IsIso κ := pullback.map_isIso _ _ _ _ _ _ _ _ _
  exact MorphismProperty.comp_mem _ _ _ hfib (MorphismProperty.rlp_of_isIso _ _)

/-- Families over two subcomplexes covering a base which agree over both glue to one over it. -/
private theorem exists_glued_family {P Y VL VR K : SSet.{0}} {L R : P.Subcomplex}
    (hcover : L ⊔ R = ⊤) {q : Y ⟶ P} {gL : VL ⟶ Y} {gR : VR ⟶ Y}
    {fL : (L : SSet.{0}) ⊗ K ⟶ VL} {fR : (R : SSet.{0}) ⊗ K ⟶ VR}
    (hfL : fL ≫ gL ≫ q = fst _ _ ≫ L.ι) (hfR : fR ≫ gR ≫ q = fst _ _ ≫ R.ι)
    (hagree : ∀ (m : SimplexCategoryᵒᵖ) (z : P.obj m) (hzL : z ∈ L.obj m) (hzR : z ∈ R.obj m)
      (s : K.obj m), (fL ≫ gL).app m (⟨z, hzL⟩, s) = (fR ≫ gR).app m (⟨z, hzR⟩, s)) :
    ∃ Φ : P ⊗ K ⟶ Y, L.ι ▷ K ≫ Φ = fL ≫ gL ∧ R.ι ▷ K ≫ Φ = fR ≫ gR ∧ Φ ≫ q = fst _ _ := by
  obtain ⟨φP, hφL, hφR⟩ := exists_glue_tensor L R (fL ≫ gL) (fR ≫ gR) hagree
  have hcov : SSet.Subcomplex.range (𝟙 P) ≤ L ⊔ R := by
    rw [hcover]
    exact le_top
  let c := SSet.Subcomplex.lift (𝟙 P) hcov
  have hcL : L.ι ≫ c = SSet.Subcomplex.homOfLE le_sup_left := (cancel_mono (L ⊔ R).ι).1 rfl
  have hcR : R.ι ≫ c = SSet.Subcomplex.homOfLE le_sup_right := (cancel_mono (L ⊔ R).ι).1 rfl
  have hL' : L.ι ▷ K ≫ c ▷ K ≫ φP = fL ≫ gL := by rw [← comp_whiskerRight_assoc, hcL, hφL]
  have hR' : R.ι ▷ K ≫ c ▷ K ≫ φP = fR ≫ gR := by rw [← comp_whiskerRight_assoc, hcR, hφR]
  refine ⟨c ▷ K ≫ φP, hL', hR', ?_⟩
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨z, s⟩ => ?_
  rcases hcover.ge m (Set.mem_univ z) with hz | hz
  · exact (congrArg (q.app m) (app_congr hL' m (⟨z, hz⟩, s))).trans
      (app_congr hfL m (⟨z, hz⟩, s))
  · exact (congrArg (q.app m) (app_congr hR' m (⟨z, hz⟩, s))).trans
      (app_congr hfR m (⟨z, hz⟩, s))

/-- A family over the base and one at an anodyne vertex, agreeing, extend to a family over the
simplex. -/
private theorem exists_extension_unionProd {P Y : SSet.{0}} {n : ℕ} (X₀ : P.Subcomplex)
    (D : (Δ[n] : SSet.{0}).Subcomplex) (hx : SSet.anodyneExtensions X₀.ι) {q : Y ⟶ P}
    (hq : Fibration q) (Φ₁ : P ⊗ (D : SSet.{0}) ⟶ Y) (Φ₂ : (X₀ : SSet.{0}) ⊗ Δ[n] ⟶ Y)
    (h₁ : Φ₁ ≫ q = fst _ _) (h₂ : Φ₂ ≫ q = fst _ _ ≫ X₀.ι)
    (h : X₀.ι ▷ (D : SSet.{0}) ≫ Φ₁ = (X₀ : SSet.{0}) ◁ D.ι ≫ Φ₂) :
    ∃ F : P ⊗ Δ[n] ⟶ Y, P ◁ D.ι ≫ F = Φ₁ ∧ X₀.ι ▷ Δ[n] ≫ F = Φ₂ ∧ F ≫ q = fst _ _ := by
  let Φ := (SSet.Subcomplex.unionProd.isPushout X₀ D).desc Φ₁ Φ₂ h
  have hΦ : Φ ≫ q = (X₀.unionProd D).ι ≫ fst P Δ[n] := by
    refine (SSet.Subcomplex.unionProd.isPushout X₀ D).hom_ext ?_ ?_
    · rw [IsPushout.inl_desc_assoc, h₁]
      rfl
    · rw [IsPushout.inr_desc_assoc, h₂]
      rfl
  have := SSet.anodyneExtensions_unionProd_ι' X₀ D hx _
    ((SSet.modelCategoryQuillen.fibration_iff _).1 hq)
  have sqF : CommSq Φ (X₀.unionProd D).ι q (fst P Δ[n]) := ⟨hΦ⟩
  refine ⟨sqF.lift, ?_, ?_, sqF.fac_right⟩
  · refine (congrArg (· ≫ sqF.lift) (show P ◁ D.ι =
      SSet.Subcomplex.unionProd.ι₁ X₀ D ≫ (X₀.unionProd D).ι from rfl)).trans
        ((Category.assoc _ _ _).trans ?_)
    rw [sqF.fac_left]
    exact IsPushout.inl_desc _ _ _ _
  · refine (congrArg (· ≫ sqF.lift) (show X₀.ι ▷ Δ[n] =
      SSet.Subcomplex.unionProd.ι₂ X₀ D ≫ (X₀.unionProd D).ι from rfl)).trans
        ((Category.assoc _ _ _).trans ?_)
    rw [sqF.fac_left]
    exact IsPushout.inr_desc _ _ _ _

/-- A family over the base in glued fibrations gives compatible sections of values and caps. -/
private theorem exists_sections_of_family (hSL : S ≤ L) (hSR : S ≤ R)
    (sq : IsPullback π b (SSet.Subcomplex.homOfLE hSR) ρ) (e : W ⟶ V) {Y L' K : SSet.{0}}
    {q : Y ⟶ P} {gL : L' ⟶ Y} {gR : R' ⟶ Y} {t : L' ⟶ V} {i : W ⟶ L'} [Mono gL]
    (hit : i ≫ t = e) (hL : IsPullback gL (t ≫ ε) q L.ι) (hR : IsPullback gR ρ q R.ι)
    (hagree : i ≫ gL = b ≫ gR) (F : P ⊗ K ⟶ Y) (hF : F ≫ q = fst _ _) :
    ∃ (FL : (L : SSet.{0}) ⊗ K ⟶ L') (FR : (R : SSet.{0}) ⊗ K ⟶ R')
      (sV : K ⟶ sectionSpace ε) (sR : K ⟶ sectionSpace ρ),
      FL ≫ gL = L.ι ▷ K ≫ F ∧ FR ≫ gR = R.ι ▷ K ≫ F ∧
        uncurry (sV ≫ sectionSpaceι ε) = FL ≫ t ∧ uncurry (sR ≫ sectionSpaceι ρ) = FR ∧
        sV ≫ sectionSpaceι ε ≫ (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hSL)).app V =
          sR ≫ discValues sq e := by
  let FL := hL.lift (L.ι ▷ K ≫ F) (fst _ _) (by rw [Category.assoc, hF, whiskerRight_fst])
  let FR := hR.lift (R.ι ▷ K ≫ F) (fst _ _) (by rw [Category.assoc, hF, whiskerRight_fst])
  have hFLg : FL ≫ gL = L.ι ▷ K ≫ F := hL.lift_fst _ _ _
  have hFRg : FR ≫ gR = R.ι ▷ K ≫ F := hR.lift_fst _ _ _
  obtain ⟨sV, hsV⟩ := exists_section_of_family ε (FL ≫ t)
    ((Category.assoc _ _ _).trans (hL.lift_snd _ _ _))
  obtain ⟨sR, hsR⟩ := exists_section_of_family ρ FR (hR.lift_snd _ _ _)
  refine ⟨FL, FR, sV, sR, hFLg, hFRg, hsV, hsR, ?_⟩
  let a := SSet.Subcomplex.homOfLE hSL
  let gW' := uncurry ((sR ≫ sectionSpaceRestrict sq) ≫ sectionSpaceι π)
  have hW'b : gW' ≫ b = SSet.Subcomplex.homOfLE hSR ▷ K ≫ FR := by
    simp only [gW', ← hsR, ← uncurry_natural_right, Category.assoc, sectionSpaceRestrict_ι]
    rw [← uncurry_pre_app, Category.assoc]
  have hW'i : gW' ≫ i = a ▷ K ≫ FL := by
    rw [← cancel_mono gL, Category.assoc, hagree, reassoc_of% hW'b, hFRg, Category.assoc, hFLg,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    rfl
  refine uncurry_injective ?_
  rw [discValues, ← Category.assoc, uncurry_pre_app, hsV, ← Category.assoc sR,
    ← Category.assoc (sR ≫ _), uncurry_natural_right]
  change a ▷ K ≫ FL ≫ t = gW' ≫ e
  rw [← hit, reassoc_of% hW'i]

/-- **Evaluation of twisted glued sections is a trivial fibration.** -/
theorem rlp_twistedEval [Fibration ε] [Fibration ρ] (hSL : S ≤ L) (hSR : S ≤ R)
    (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ S)
    (sq : IsPullback π b (SSet.Subcomplex.homOfLE hSR) ρ) (e : W ⟶ V)
    (he : e ≫ ε = π ≫ SSet.Subcomplex.homOfLE hSL)
    (hfib : (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.lift e π he))
    (x : (L : SSet.{0}) _⦋0⦌)
    (hx : SSet.anodyneExtensions (SSet.Subcomplex.ofSimplex x.1).ι) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.fst (sectionSpaceι ε ≫
          (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hSL)).app V) (discValues sq e) ≫
        sectionEval ε x) := by
  let a := SSet.Subcomplex.homOfLE hSL
  let aR := SSet.Subcomplex.homOfLE hSR
  -- the values extended so that their part over `S` is the caps
  have he' : e ≫ ε = (π ≫ SSet.Subcomplex.toRange a) ≫ (SSet.Subcomplex.range a).ι := by
    rw [Category.assoc, SSet.Subcomplex.toRange_ι]
    exact he
  have hfib' := rlp_lift_toRange a e he hfib he'
  obtain ⟨L', t, i, ht, hit, sqi⟩ := exists_trivialFibration_extension ε _ e he' hfib'
  have sqL : IsPullback π i a (t ≫ ε) := sqi.flip.of_iso
    (Iso.refl _) (asIso (SSet.Subcomplex.toRange a)).symm (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)
  have := fibration_of_rlp ht
  obtain ⟨Y, q, gL, gR, hq, hL, hR, hagree⟩ :=
    exists_fibration_glue hSL hSR hcover hinf (t ≫ ε) ρ sqL sq
  have : Mono gL := hL.mono_fst_of_mono
  have : Mono gR := hR.mono_fst_of_mono
  have hmonoR : ∀ K : SSet.{0}, Mono (a ▷ K) := fun K => ⟨fun u v w =>
    CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono a).1 (by simpa using w =≫ fst _ _))
      (by simpa using w =≫ snd _ _)⟩
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {φ bot} w => ?_⟩
  let D := (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex)
  -- the families of the partial section
  let fV := uncurry ((φ ≫ pullback.fst _ _) ≫ sectionSpaceι ε)
  let fR := uncurry ((φ ≫ pullback.snd _ _) ≫ sectionSpaceι ρ)
  let gW := uncurry ((φ ≫ pullback.snd _ _ ≫ sectionSpaceRestrict sq) ≫ sectionSpaceι π)
  have hgWb : gW ≫ b = aR ▷ (D : SSet.{0}) ≫ fR := by
    simp only [gW, fR, ← uncurry_natural_right, Category.assoc, sectionSpaceRestrict_ι]
    rw [← Category.assoc (pullback.snd _ _), ← Category.assoc, uncurry_pre_app]
  have hgWe : gW ≫ e = a ▷ (D : SSet.{0}) ≫ fV := by
    simp only [gW, fV, ← uncurry_natural_right, Category.assoc]
    rw [← uncurry_pre_app]
    simp only [Category.assoc]
    exact congrArg (fun z => uncurry (φ ≫ z)) pullback.condition.symm
  -- lifted to the extended values
  have sqf : CommSq (gW ≫ i) (a ▷ (D : SSet.{0})) t fV := ⟨by rw [Category.assoc, hit, hgWe]⟩
  have := ht (a ▷ (D : SSet.{0})) (hmonoR _)
  let l := sqf.lift
  have hlp : l ≫ t ≫ ε = fst _ _ := by
    rw [sqf.fac_right_assoc]
    exact uncurry_sectionSpaceι_comp ε _
  -- glued to a family over `P`
  have hlq : l ≫ gL ≫ q = fst _ _ ≫ L.ι := by rw [hL.w, ← hlp]; simp only [Category.assoc]
  have hfRq : fR ≫ gR ≫ q = fst _ _ ≫ R.ι := by
    rw [hR.w, ← uncurry_sectionSpaceι_comp ρ (φ ≫ pullback.snd _ _), Category.assoc]
  obtain ⟨Φ₁, hΦL, hΦR, hΦq⟩ := exists_glued_family hcover hlq hfRq fun m z hzL hzR s => by
    let z' : (S : SSet.{0}).obj m := ⟨z, hinf m ⟨hzL, hzR⟩⟩
    refine (congrArg (gL.app m) (app_congr sqf.fac_left m (z', s))).trans ?_
    refine (app_congr (gW ≫= hagree) m (z', s)).trans ?_
    exact congrArg (gR.app m) (app_congr hgWb m (z', s))
  -- the value at the vertex
  let X₀ := SSet.Subcomplex.ofSimplex x.1
  let xL : (X₀ : SSet.{0}) ⟶ (L : SSet.{0}) := SSet.const x
  have hxL : xL ≫ L.ι = X₀.ι := by
    rw [SSet.const_comp, SSet.Subcomplex.ofSimplex_ι]
    rfl
  let vB := bot ≫ pullback.fst ε (SSet.const (X := Δ[0]) x)
  have hv : D.ι ≫ vB = lift (SSet.const x) (𝟙 _) ≫ fV := by
    rw [← Category.assoc, ← w.w]
    simp only [Category.assoc]
    rw [← Category.assoc φ, comp_sectionEval_fst]
  have sqx : CommSq (xL ▷ (D : SSet.{0}) ≫ l) ((X₀ : SSet.{0}) ◁ D.ι) t (snd _ _ ≫ vB) := ⟨by
    rw [Category.assoc, sqf.fac_right, whiskerLeft_snd_assoc, hv, ← Category.assoc]
    congr 1⟩
  have : Mono ((X₀ : SSet.{0}) ◁ D.ι) := ⟨fun u v w => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ fst _ _) ((cancel_mono D.ι).1 (by simpa using w =≫ snd _ _))⟩
  have := ht ((X₀ : SSet.{0}) ◁ D.ι) this
  let lB := sqx.lift
  have hlB : lB ≫ t ≫ ε = fst _ _ ≫ xL := by
    rw [sqx.fac_right_assoc]
    simp only [vB, Category.assoc, pullback.condition, SSet.comp_const, xL]
  obtain ⟨F, hF₁, hF₂, hFq⟩ := exists_extension_unionProd X₀ D hx hq Φ₁ (lB ≫ gL) hΦq
    (by rw [Category.assoc, hL.w, Category.assoc t ε, reassoc_of% hlB, hxL])
    (by rw [← hxL, comp_whiskerRight_assoc, hΦL, sqx.fac_left_assoc, Category.assoc])
  obtain ⟨FL, FR, sV, sR, hFLg, hFRg, hsV, hsR, hcomp⟩ :=
    exists_sections_of_family hSL hSR sq e hit hL hR hagree F hFq
  refine CommSq.HasLift.mk' ⟨pullback.lift sV sR hcomp, ?_, ?_⟩
  · have h₁ : (L : SSet.{0}) ◁ D.ι ≫ FL = l := by
      rw [← cancel_mono gL, Category.assoc, hFLg, whisker_exchange_assoc, hF₁, hΦL]
    have h₂ : (R : SSet.{0}) ◁ D.ι ≫ FR = fR := by
      rw [← cancel_mono gR, Category.assoc, hFRg, whisker_exchange_assoc, hF₁, hΦR]
    have key : ∀ {Q K : SSet.{0}} {η : Q ⟶ K} (u v : (D : SSet.{0}) ⟶ sectionSpace η),
        uncurry (u ≫ sectionSpaceι η) = uncurry (v ≫ sectionSpaceι η) → u = v :=
      fun u v h => pullback.hom_ext (uncurry_injective h) (Subsingleton.elim _ _)
    refine pullback.hom_ext (key _ _ ?_) (key _ _ ?_)
    · rw [Category.assoc D.ι, pullback.lift_fst, Category.assoc D.ι, uncurry_natural_left, hsV,
        reassoc_of% h₁]
      exact sqf.fac_right
    · rw [Category.assoc D.ι, pullback.lift_snd, Category.assoc D.ι, uncurry_natural_left, hsR, h₂]
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [pullback.lift_fst_assoc, Category.assoc, comp_sectionEval_fst, hsV]
    let x₀ : (Δ[n] : SSet.{0}) ⟶ (X₀ : SSet.{0}) :=
      SSet.const ⟨x.1, SSet.Subcomplex.mem_ofSimplex_obj x.1⟩
    have h₃ : xL ▷ Δ[n] ≫ FL = lB := by
      rw [← cancel_mono gL, Category.assoc, hFLg, ← comp_whiskerRight_assoc, hxL, hF₂]
    rw [show lift (SSet.const x) (𝟙 _) = lift x₀ (𝟙 _) ≫ xL ▷ Δ[n] by
      ext1 <;> simp [x₀, xL, SSet.comp_const], Category.assoc, reassoc_of% h₃, sqx.fac_right,
      lift_snd_assoc, Category.id_comp]

/-- **Twisted glued sections over a weakly contractible simplicial set are the fibre at a
vertex.** -/
theorem isWeakEquivalence_twistedEval [Fibration ε] [Fibration ρ] (hSL : S ≤ L) (hSR : S ≤ R)
    (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ S) (hP : HigherCat.IsWeakEquivalence (toUnit P))
    (sq : IsPullback π b (SSet.Subcomplex.homOfLE hSR) ρ) (e : W ⟶ V)
    (he : e ≫ ε = π ≫ SSet.Subcomplex.homOfLE hSL)
    (hfib : (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.lift e π he))
    (x : (L : SSet.{0}) _⦋0⦌) :
    Canon.IsWeakEquivalence
      (pullback.fst (sectionSpaceι ε ≫
          (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hSL)).app V) (discValues sq e) ≫
        sectionEval ε x) :=
  Canon.IsWeakEquivalence.of_rlp
    (rlp_twistedEval hSL hSR hcover hinf sq e he hfib x (anodyneExtensions_ofSimplex_ι hP x.1))

end TangleGeneral.Glued

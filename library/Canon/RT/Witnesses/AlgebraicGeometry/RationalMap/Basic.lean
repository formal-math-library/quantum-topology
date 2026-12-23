import Canon.AlgebraicGeometry.RationalMap.Basic
import Canon.AlgebraicGeometry.RationalMap.Basic.Sanity
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Limits

noncomputable section

universe u

open CategoryTheory Limits

namespace RT.Witnesses.AlgebraicGeometry.RationalMap.Basic

open _root_.AlgebraicGeometry

/-- The fold map `B ⨿ B ⟶ B`. -/
def fold (B : Scheme.{u}) : B ⨿ B ⟶ B := coprod.desc (𝟙 B) (𝟙 B)

lemma eq_comp_inr {B T : Scheme.{u}} (h : T ⟶ B ⨿ B)
    (hh : Set.range h ⊆ Set.range (coprod.inr : B ⟶ B ⨿ B)) :
    h = (h ≫ fold B) ≫ coprod.inr := by
  rw [← IsOpenImmersion.lift_fac coprod.inr h hh]
  simp only [fold, Category.assoc, coprod.inr_desc_assoc, Category.id_comp]

lemma eq_comp_inl {B T : Scheme.{u}} (h : T ⟶ B ⨿ B)
    (hh : Set.range h ⊆ Set.range (coprod.inl : B ⟶ B ⨿ B)) :
    h = (h ≫ fold B) ≫ coprod.inl := by
  rw [← IsOpenImmersion.lift_fac coprod.inl h hh]
  simp only [fold, Category.assoc, coprod.inl_desc_assoc, Category.id_comp]

/-- Maps `S ⟶ B ⨿ B` over `s : S ⟶ B` correspond to clopens of `S` (the preimage of the second
copy). -/
theorem existsUnique_fold {B S : Scheme.{u}} (s : S ⟶ B) (V : S.Opens)
    (hV : IsClosed (V : Set S)) :
    ∃! f : {f : S ⟶ B ⨿ B // f ≫ fold B = s},
      f.1 ⁻¹ᵁ (coprod.inr : B ⟶ B ⨿ B).opensRange = V := by
  let W : S.Opens := ⟨(V : Set S)ᶜ, hV.isOpen_compl⟩
  have hc : IsCompl V.ι.opensRange W.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, ← SetLike.coe_set_eq]; simp [W]
    · rw [codisjoint_iff, ← SetLike.coe_set_eq]; simp [W]
  obtain ⟨hcol⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl V.ι W.ι hc
  obtain ⟨f, hfV, hfW⟩ : {f : S ⟶ B ⨿ B //
      V.ι ≫ f = V.ι ≫ s ≫ coprod.inr ∧ W.ι ≫ f = W.ι ≫ s ≫ coprod.inl} :=
    BinaryCofan.IsColimit.desc' hcol (V.ι ≫ s ≫ coprod.inr) (W.ι ≫ s ≫ coprod.inl)
  have hinl := (isCompl_range_inl_inr B B).eq_compl
  refine ⟨⟨f, ?_⟩, ?_, ?_⟩
  · apply BinaryCofan.IsColimit.hom_ext hcol
    · change V.ι ≫ f ≫ fold B = V.ι ≫ s
      rw [reassoc_of% hfV]; simp only [fold, coprod.inr_desc, Category.comp_id]
    · change W.ι ≫ f ≫ fold B = W.ι ≫ s
      rw [reassoc_of% hfW]; simp only [fold, coprod.inl_desc, Category.comp_id]
  · ext x
    change f x ∈ Set.range (coprod.inr : B ⟶ B ⨿ B) ↔ x ∈ V
    by_cases hx : x ∈ V
    · have e : f x = (coprod.inr : B ⟶ B ⨿ B) (s x) := by
        have e := Scheme.Hom.comp_apply V.ι f ⟨x, hx⟩
        rw [hfV] at e
        simp only [Scheme.Opens.ι_apply] at e
        exact e.symm
      simp [e, hx]
    · have e : f x = (coprod.inl : B ⟶ B ⨿ B) (s x) := by
        have e := Scheme.Hom.comp_apply W.ι f ⟨x, hx⟩
        rw [hfW] at e
        simp only [Scheme.Opens.ι_apply] at e
        exact e.symm
      simp only [e, hx, iff_false]
      rintro ⟨y, hy⟩
      exact inl_ne_inr B B (s x) y hy.symm
  · rintro ⟨g, hg⟩ hgV
    apply Subtype.ext
    apply BinaryCofan.IsColimit.hom_ext hcol
    · change V.ι ≫ g = V.ι ≫ f
      rw [hfV, eq_comp_inr (V.ι ≫ g)]
      · simp only [Category.assoc, reassoc_of% hg]
      rintro _ ⟨y, rfl⟩
      have hy : V.ι y ∈ g ⁻¹ᵁ (coprod.inr : B ⟶ B ⨿ B).opensRange := by
        rw [hgV]; exact y.2
      simpa using hy
    · change W.ι ≫ g = W.ι ≫ f
      rw [hfW, eq_comp_inl (W.ι ≫ g)]
      · simp only [Category.assoc, reassoc_of% hg]
      rintro _ ⟨y, rfl⟩
      have hy : W.ι y ∉ g ⁻¹ᵁ (coprod.inr : B ⟶ B ⨿ B).opensRange := by
        rw [hgV]; exact y.2
      rw [hinl]
      simpa using hy

lemma mk_ι_le_iff {P : Scheme.{u}} {U U' : P.Opens} :
    Subobject.mk U.ι ≤ Subobject.mk U'.ι → U ≤ U' := by
  intro h x hx
  have e := Scheme.Hom.comp_apply (Subobject.ofMkLEMk _ _ h) U'.ι ⟨x, hx⟩
  rw [Subobject.ofMkLEMk_comp] at e
  simp only [Scheme.Opens.ι_apply] at e
  rw [SetLike.mem_coe.symm, show x = _ from e]
  exact Subtype.prop _

lemma mk_ι_injective {P : Scheme.{u}} {U U' : P.Opens}
    (h : Subobject.mk U.ι = Subobject.mk U'.ι) : U = U' :=
  le_antisymm (mk_ι_le_iff h.le) (mk_ι_le_iff h.ge)

lemma pullback_mk_ι {P Q : Scheme.{u}} (g : P ⟶ Q) (U : Q.Opens) :
    (Subobject.pullback g).obj (Subobject.mk U.ι) = Subobject.mk (g ⁻¹ᵁ U).ι :=
  Subobject.pullback_obj_mk (isPullback_morphismRestrict g U)

lemma eq_mk_opensRange {P : Scheme.{u}} (Z : Subobject P) [IsOpenImmersion Z.arrow] :
    Z = Subobject.mk Z.arrow.opensRange.ι := by
  conv_lhs => rw [← Subobject.mk_arrow Z]
  exact Subobject.mk_eq_mk_of_comm _ _
    (IsOpenImmersion.isoOfRangeEq Z.arrow _ (by rw [Scheme.Opens.range_ι]; rfl))
    (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _)

/-- A family of finite subschemes of `B` over `B` is an open (and closed) subscheme: a flat
monomorphism of finite presentation is an open immersion. -/
lemma isOpenImmersion_of_family {B S : Scheme.{u}} (s : S ⟶ B)
    (Z : Subobject (pullback s (𝟙 B))) (hZ : IsFiniteSubschemeFamily (𝟙 B) s Z) :
    IsOpenImmersion Z.arrow := by
  obtain ⟨-, -, h3, h4⟩ := hZ
  have := IsOpenImmersion.of_flat_of_mono (Z.arrow ≫ pullback.fst s (𝟙 B))
  have e : Z.arrow = (Z.arrow ≫ pullback.fst s (𝟙 B)) ≫ inv (pullback.fst s (𝟙 B)) := by simp
  rw [e]
  infer_instance

/-- The universal family over `B ⨿ B`: the second copy, inside `(B ⨿ B) ×_B B`. -/
def secondCopy (B : Scheme.{u}) : (pullback (fold B) (𝟙 B)).Opens :=
  pullback.fst (fold B) (𝟙 B) ⁻¹ᵁ (coprod.inr : B ⟶ B ⨿ B).opensRange

lemma isClosed_range_inr (B : Scheme.{u}) : IsClosed (Set.range (coprod.inr : B ⟶ B ⨿ B)) := by
  rw [← (isCompl_range_inl_inr B B).compl_eq]
  exact (coprod.inl : B ⟶ B ⨿ B).isOpenEmbedding.isOpen_range.isClosed_compl

instance (B : Scheme.{u}) : IsClosedImmersion (secondCopy B).ι := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  exact (isClosed_range_inr B).preimage (pullback.fst (fold B) (𝟙 B)).continuous

lemma isFiniteSubschemeFamily_secondCopy (B : Scheme.{u}) :
    IsFiniteSubschemeFamily (𝟙 B) (fold B) (Subobject.mk (secondCopy B).ι) := by
  rw [IsFiniteSubschemeFamily, ← Subobject.underlyingIso_hom_comp_eq_mk]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **The Hilbert scheme of points of `X = B` over `B`** (`p = 𝟙 B`): `Σ = B ⨿ B = Sym⁰ ⊔ Sym¹`,
with universal family the second copy `B ↪ (B ⨿ B) ×_B B`. A family over `S` is a clopen of `S`
(the empty subscheme, the whole of `S`, or a mixture over the components), classified by the map
`S ⟶ B ⨿ B` sending it to the second copy and its complement to the first. -/
def hilbertSchemeOfPointsSelf (B : Scheme.{u}) : HilbertSchemeOfPoints (𝟙 B) where
  carrier := B ⨿ B
  toBase := fold B
  family := Subobject.mk (secondCopy B).ι
  isFiniteSubschemeFamily_family := isFiniteSubschemeFamily_secondCopy B
  existsUnique_classifying := by
    intro S _ s Z hZ
    have := isOpenImmersion_of_family s Z hZ
    have hcl : IsClosed (Set.range Z.arrow) := hZ.1.isClosedEmbedding.isClosed_range
    let σ : S ⟶ pullback s (𝟙 B) := inv (pullback.fst s (𝟙 B))
    let V : S.Opens := σ ⁻¹ᵁ Z.arrow.opensRange
    have hV : IsClosed (V : Set S) := hcl.preimage σ.continuous
    rw [eq_mk_opensRange Z]
    refine (existsUnique_congr fun f => ?_).mpr (existsUnique_fold s V hV)
    rw [pullback_mk_ι]
    have hm : pullback.map s (𝟙 B) (fold B) (𝟙 B) f.1 (𝟙 B) (𝟙 B)
        (by rw [Category.comp_id, f.2]) rfl
        ≫ pullback.fst (fold B) (𝟙 B) = pullback.fst s (𝟙 B) ≫ f.1 :=
      pullback.lift_fst _ _ _
    constructor
    · intro h
      have h' := congrArg (fun U => σ ⁻¹ᵁ U) (mk_ι_injective h)
      change _ = σ ⁻¹ᵁ Z.arrow.opensRange
      rw [← h', secondCopy, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        Category.assoc, hm, IsIso.inv_hom_id_assoc]
    · intro h
      have e : pullback.map s (𝟙 B) (fold B) (𝟙 B) f.1 (𝟙 B) (𝟙 B)
          (by rw [Category.comp_id, f.2]) rfl ⁻¹ᵁ secondCopy B = Z.arrow.opensRange := by
        rw [secondCopy, ← Scheme.Hom.comp_preimage, hm, Scheme.Hom.comp_preimage, h,
          ← Scheme.Hom.comp_preimage, IsIso.hom_inv_id]
        rfl
      rw [e]

/-- **Model.** The Hilbert scheme of points of the point `Spec ℚ` over `Spec ℚ`:
`Σ = Spec ℚ ⨿ Spec ℚ` (`Sym⁰ ⊔ Sym¹` of a point), with universal family the second copy. -/
def hilbertSchemeOfPointsSpecRat :
    HilbertSchemeOfPoints (𝟙 (Spec (CommRingCat.of ℚ))) :=
  hilbertSchemeOfPointsSelf _

/-- Not vacuous: over a nonempty base, `Σ = B ⨿ B ⟶ B` is not an isomorphism (unlike `Σ(∅) = B`):
the empty subscheme and the whole point are two different families. -/
theorem not_isIso_toBase_hilbertSchemeOfPointsSelf (B : Scheme.{u}) [Nonempty B] :
    ¬ IsIso (hilbertSchemeOfPointsSelf B).toBase := by
  intro h
  have h' : IsIso (fold B) := h
  have e : (coprod.inl : B ⟶ B ⨿ B) = coprod.inr := by
    rw [← cancel_mono (fold B)]
    simp only [fold, coprod.inl_desc, coprod.inr_desc]
  obtain ⟨b⟩ := ‹Nonempty B›
  exact inl_ne_inr B B b b (by rw [e])

theorem not_isIso_toBase_hilbertSchemeOfPointsSpecRat :
    ¬ IsIso hilbertSchemeOfPointsSpecRat.toBase :=
  not_isIso_toBase_hilbertSchemeOfPointsSelf _

/-- The affine line `𝔸¹_ℚ = Spec ℚ[X]`. -/
abbrev affineLineRat : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℚ))

/-- The open `D(X) = 𝔸¹_ℚ ∖ {0}`. -/
def basicOpenX : affineLineRat.Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ)

/-- The closed set `V(X) = {0}`, the complement of `D(X)`. -/
def zeroLocusX : TopologicalSpace.Closeds affineLineRat :=
  ⟨(basicOpenX : Set affineLineRat)ᶜ, basicOpenX.isOpen.isClosed_compl⟩

/-- **Model.** `V = 𝔸¹_ℚ − D(X)`, the origin of the affine line with its reduced induced
structure: the closed subscheme cut out by the vanishing ideal of `V(X)`. -/
def complementSubschemeBasicOpenX : basicOpenX.ComplementSubscheme where
  carrier := (Scheme.IdealSheafData.vanishingIdeal zeroLocusX).subscheme
  ι := (Scheme.IdealSheafData.vanishingIdeal zeroLocusX).subschemeι
  isClosedImmersion := inferInstance
  range_eq := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl

/-- Not vacuous: the origin `(X)` lies in `V`, so `V` is nonempty. -/
theorem nonempty_complementSubschemeBasicOpenX_carrier :
    Nonempty complementSubschemeBasicOpenX.carrier := by
  let x : PrimeSpectrum (Polynomial ℚ) :=
    ⟨Ideal.span {Polynomial.X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr
      Polynomial.prime_X⟩
  have hx : x ∈ Set.range complementSubschemeBasicOpenX.ι := by
    rw [complementSubschemeBasicOpenX.range_eq]
    intro hmem
    exact (PrimeSpectrum.mem_basicOpen _ x).mp hmem (Ideal.subset_span rfl)
  obtain ⟨v, -⟩ := hx
  exact ⟨v⟩

/-- Not vacuous: the generic point `(0)` lies in `U = D(X)`, so `V` is a proper closed subset. -/
theorem not_surjective_complementSubschemeBasicOpenX_ι :
    ¬ Function.Surjective complementSubschemeBasicOpenX.ι := by
  intro h
  let x : PrimeSpectrum (Polynomial ℚ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hx : x ∈ Set.range complementSubschemeBasicOpenX.ι := h x
  rw [complementSubschemeBasicOpenX.range_eq] at hx
  apply hx
  exact (PrimeSpectrum.mem_basicOpen _ x).mpr Polynomial.X_ne_zero

end RT.Witnesses.AlgebraicGeometry.RationalMap.Basic

import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.LogChart
import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.Sanity
import Canon.Lemmas.AlgebraicGeometry.LogCoordinates
import Canon.Lemmas.AlgebraicGeometry.EquivariantChart

/-!
# Tests of the logarithmic coordinate charts

The chart `φ_α` does not depend on the partial map on which the coordinates are read, and the
exponentials of its entries are the coordinates of the point.  On the torus `𝔾_mⁿ` with its
identity chart it sends a positive point to the logarithms of its coordinates (the point `x = 2`
of `𝔾_m¹` to `log 2`) and is a bijection from the positive part onto `ℝⁿ`; in the chart `x⁻¹` of
the torus it is the negative of the chart `x`.

The chart `φ_α` is a bijection from the positive part onto `ℝⁿ` in two general cases:

* the chart `ψ_α` is regular, that is, an open immersion of the torus, and the scheme is reduced
  and separated (`logChart_bijective_of_isOpenImmersion`); so every chart `φ_α` of a regular
  positive atlas of such a scheme is a bijection (`logChart_bijective_of_isRegular`);
* the coordinates of the chart `ψ_α` embed the scheme in the torus: the inverse of `ψ_α` is a
  monomorphism into the torus (`logChart_bijective_of_mono`).

These give the bijection for both charts `x` and `x⁻¹` of the torus, for the chart `x` given only
on a part of `𝔾_m¹`, for the open subscheme `{1 + x ≠ 0}` of `𝔾_m¹`, which is not a torus and
whose chart is not regular, and for the charts `c x` of `𝔾_m¹`, where `c` is a positive rational
number; the chart `φ` of `c x` is the chart `φ` of `x` moved by `log c`.
-/

noncomputable section

namespace LogChartSanity

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.LaurentRealPoint

/-! ### Every positive atlas -/

section General

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

/-- The chart `φ_α` is well defined: its entries at a positive point `p` are the logarithms of
the coordinates of `p`, read on any partial map `g` that represents the inverse of the chart
`ψ_α` and whose domain contains `p`. -/
theorem logChart_eq (α : A.Index) (p : A.positivePart) (g : X.PartialMap (standardTorus n))
    (q : Spec (.of ℝ) ⟶ g.domain) (hg : g.toRationalMap = (A.chart α).symm.toRationalMap)
    (hq : q ≫ g.domain.ι = p.1) (j : Fin n) :
    A.logChart α p j = Real.log (standardTorus.coordinateValue (q ≫ g.hom) j) :=
  A.logCoordinates_eq α p g q hg hq j

/-- The coordinates of a positive point are positive real numbers, and the chart `φ_α` records
their logarithms: the exponential of the `j`-th entry of `φ_α(p)` is the `j`-th coordinate
of `p`. -/
theorem exp_logChart (α : A.Index) (p : A.positivePart) (g : X.PartialMap (standardTorus n))
    (q : Spec (.of ℝ) ⟶ g.domain) (hg : g.toRationalMap = (A.chart α).symm.toRationalMap)
    (hq : q ≫ g.domain.ι = p.1) (j : Fin n) :
    0 < standardTorus.coordinateValue (q ≫ g.hom) j ∧
      Real.exp (A.logChart α p j) = standardTorus.coordinateValue (q ≫ g.hom) j := by
  have hpos := A.coordinateValue_pos α p g q hg hq j
  exact ⟨hpos, by rw [logChart_eq A α p g q hg hq j, Real.exp_log hpos]⟩

/-- The chart `φ_α` is the map of logarithmic coordinates `logCoordinates`. -/
theorem logChart_eq_logCoordinates (α : A.Index) : A.logChart α = A.logCoordinates α :=
  rfl

end General

/-! ### The torus with its identity chart -/

/-- On the torus `𝔾_mⁿ` with its identity chart, the chart `φ` sends a positive point to the
logarithms of its coordinates. -/
theorem logChart_tautAtlas {n : ℕ} (p : (StandardTorusAtlas.tautAtlas n).positivePart)
    (j : Fin n) :
    (StandardTorusAtlas.tautAtlas n).logChart () p j =
      Real.log (standardTorus.coordinateValue p.1 j) :=
  StandardTorusAtlas.logCoordinates_tautAtlas p j

/-- The chart `φ` of `𝔾_m¹` sends the point `x = 2` to `log 2`. -/
theorem logChart_pointAt_two :
    (StandardTorusAtlas.tautAtlas 1).logChart ()
      ⟨pointAt fun _ : Fin 1 => Units.mk0 (2 : ℝ) two_ne_zero,
        StandardTorusAtlas.pointAt_two_mem_positivePart⟩ 0 = Real.log 2 :=
  StandardTorusAtlas.logCoordinates_pointAt_two

/-- The value `log 2` of the chart at `x = 2` is positive and less than `1`: it is neither `0`,
nor the coordinate `2` itself. -/
theorem logChart_pointAt_two_mem_Ioo :
    (StandardTorusAtlas.tautAtlas 1).logChart ()
      ⟨pointAt fun _ : Fin 1 => Units.mk0 (2 : ℝ) two_ne_zero,
        StandardTorusAtlas.pointAt_two_mem_positivePart⟩ 0 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [logChart_pointAt_two]
  exact ⟨Real.log_pos one_lt_two, StandardTorusAtlas.log_two_lt_one⟩

/-- The chart `φ` sends the positive point of `𝔾_mⁿ` with coordinates `exp y₁, …, exp yₙ`
to `y`. -/
theorem logChart_expPoint {n : ℕ} (y : Fin n → ℝ) :
    (StandardTorusAtlas.tautAtlas n).logChart () (StandardTorusAtlas.expPoint y) = y :=
  funext (StandardTorusAtlas.logCoordinates_expPoint y)

/-- On the torus `𝔾_mⁿ` the chart `φ` is a bijection from the positive part onto `ℝⁿ`. -/
theorem logChart_tautAtlas_bijective (n : ℕ) :
    Function.Bijective ((StandardTorusAtlas.tautAtlas n).logChart ()) :=
  StandardTorusAtlas.logCoordinates_tautAtlas_bijective

/-- The real point `x = -1` of `𝔾_m¹` is not in the positive part, on which the chart is
defined. -/
theorem pointAt_neg_one_notMem_positivePart :
    pointAt (fun _ : Fin 1 => (-1 : ℝˣ)) ∉ (StandardTorusAtlas.tautAtlas 1).positivePart :=
  fun h => by
    have := (StandardTorusAtlas.pointAt_mem_positivePart_iff _).mp h 0
    norm_num at this

/-! ### The torus with the charts `x` and `x⁻¹` -/

/-- On the torus with the two charts `x` and `x⁻¹`, the chart `φ` of `x⁻¹` is the negative of
the chart `φ` of `x`: the charts of two coordinate systems differ. -/
theorem logChart_invAtlas_true {n : ℕ} (p : (PositiveAtlasSanity.invAtlas n).positivePart)
    (j : Fin n) :
    (PositiveAtlasSanity.invAtlas n).logChart true p j =
      -(PositiveAtlasSanity.invAtlas n).logChart false p j :=
  PositiveAtlasSanity.logCoordinates_invAtlas_true p j

/-! ### Regular charts -/

/-- A morphism `φ` from the torus to a separated scheme that gives the rational map of a
birational chart `ψ` agrees with `ψ` on the whole source of `ψ`. -/
theorem source_ι_comp_eq {X : Scheme.{0}} [X.IsSeparated] {n : ℕ}
    (ψ : (standardTorus n).PartialIso X) (φ : standardTorus n ⟶ X)
    (hφ : φ.toRationalMap = ψ.toRationalMap) : ψ.source.ι ≫ φ = ψ.iso.hom ≫ ψ.target.ι := by
  obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hφ
  have hWl' : W ≤ (⊤ : (standardTorus n).Opens) := hWl
  have hWr' : W ≤ ψ.source := hWr
  have hdom : IsDominant ((standardTorus n).homOfLE hWr') :=
    AlgebraicGeometry.Opens.isDominant_homOfLE hW hWr'
  refine ext_of_isDominant (ι := (standardTorus n).homOfLE hWr') ?_
  have e' : (standardTorus n).homOfLE hWl' ≫ (standardTorus n).topIso.hom ≫ φ =
      (standardTorus n).homOfLE hWr' ≫ ψ.iso.hom ≫ ψ.target.ι := e
  rw [← e']
  change (standardTorus n).homOfLE hWr' ≫ ψ.source.ι ≫ φ =
    (standardTorus n).homOfLE hWl' ≫ (⊤ : (standardTorus n).Opens).ι ≫ φ
  rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]

/-- The inverse of an open immersion `φ` of the torus in an irreducible scheme `X`, as a partial
map from `X` to the torus: it is defined on the image of `φ`. -/
def inversePartialMap {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (φ : standardTorus n ⟶ X)
    [IsOpenImmersion φ] : X.PartialMap (standardTorus n) where
  domain := φ.opensRange
  dense_domain := φ.opensRange.2.dense
    ⟨φ (Classical.arbitrary (standardTorus n)), Set.mem_range_self _⟩
  hom := φ.isoOpensRange.inv

section Regular

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n) (α : A.Index)
  (φ : standardTorus n ⟶ X) (hφ : φ.toRationalMap = (A.chart α).toRationalMap)

include hφ

/-- When the chart `ψ_α` is a morphism `φ`, defined on the whole torus, every partial map `g` that
represents the inverse of the chart is inverted by `φ` on its whole domain. -/
theorem partialMap_hom_comp_eq [IsReduced X] [X.IsSeparated] (g : X.PartialMap (standardTorus n))
    (hg : g.toRationalMap = (A.chart α).symm.toRationalMap) : g.hom ≫ φ = g.domain.ι := by
  obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg
  have hWr' : W ≤ (A.chart α).target := hWr
  have e' : X.homOfLE hWl ≫ g.hom =
      X.homOfLE hWr' ≫ (A.chart α).iso.inv ≫ (A.chart α).source.ι := e
  have hdom : IsDominant (X.homOfLE hWl) := AlgebraicGeometry.Opens.isDominant_homOfLE hW hWl
  refine ext_of_isDominant (ι := X.homOfLE hWl) ?_
  rw [reassoc_of% e', source_ι_comp_eq (A.chart α) φ hφ, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι,
    Scheme.homOfLE_ι]

/-- When the chart `ψ_α` is a morphism `φ`, defined on the whole torus, and the scheme is reduced
and separated, the chart `φ_α` is one to one: a positive point is the image under `ψ_α` of the
point of the torus with the same coordinates. -/
theorem logChart_injective_of_toRationalMap_eq [IsReduced X] [X.IsSeparated] :
    Function.Injective (A.logChart α) := fun p p' h => by
  obtain ⟨g, q, hg, hq, hpos⟩ := p.2 α
  obtain ⟨g', q', hg', hq', hpos'⟩ := p'.2 α
  have ht : q ≫ g.hom = q' ≫ g'.hom := StandardTorusAtlas.hom_ext_coordinateValue fun j => by
    have hj := congrFun h j
    rw [logChart_eq A α p g q hg hq j, logChart_eq A α p' g' q' hg' hq' j] at hj
    exact Real.log_injOn_pos (hpos j) (hpos' j) hj
  refine Subtype.ext ?_
  rw [← hq, ← hq', ← partialMap_hom_comp_eq A α φ hφ g hg,
    ← partialMap_hom_comp_eq A α φ hφ g' hg', ← Category.assoc, ← Category.assoc, ht]

variable [IsOpenImmersion φ]

/-- When the chart `ψ_α` is regular, given by the open immersion `φ` of the torus, the inverse of
`φ` on its image represents the inverse of the chart. -/
theorem toRationalMap_inversePartialMap [X.IsSeparated] :
    (inversePartialMap φ).toRationalMap = (A.chart α).symm.toRationalMap := by
  have hW : Dense ((φ.opensRange ⊓ (A.chart α).target : X.Opens) : Set X) :=
    (inversePartialMap φ).dense_domain.inter_of_isOpen_left (A.chart α).dense_target
      φ.opensRange.2
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr
    ⟨φ.opensRange ⊓ (A.chart α).target, hW, inf_le_left, inf_le_right, ?_⟩
  change X.homOfLE inf_le_left ≫ φ.isoOpensRange.inv =
    X.homOfLE inf_le_right ≫ (A.chart α).iso.inv ≫ (A.chart α).source.ι
  rw [← cancel_mono φ, Category.assoc, Category.assoc, Category.assoc,
    Scheme.Hom.isoOpensRange_inv_comp, source_ι_comp_eq (A.chart α) φ hφ,
    Iso.inv_hom_id_assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]

/-- When the chart `ψ_α` is regular, the chart `φ_α` is onto `ℝⁿ`: the image under `ψ_α` of the
point of the torus with coordinates `exp y₁, …, exp yₙ` is a positive point, sent to `y`. -/
theorem logChart_surjective_of_isOpenImmersion [X.IsSeparated] :
    Function.Surjective (A.logChart α) := fun y => by
  have hpos := (StandardTorusAtlas.mem_positivePart_tautAtlas_iff _).mp
    (StandardTorusAtlas.expPoint y).2
  have hg := toRationalMap_inversePartialMap A α φ hφ
  obtain ⟨q, hq, hq'⟩ : ∃ q : Spec (.of ℝ) ⟶ (inversePartialMap φ).domain,
      q ≫ (inversePartialMap φ).domain.ι = (StandardTorusAtlas.expPoint y).1 ≫ φ ∧
        q ≫ (inversePartialMap φ).hom = (StandardTorusAtlas.expPoint y).1 :=
    ⟨(StandardTorusAtlas.expPoint y).1 ≫ φ.isoOpensRange.hom,
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) φ.isoOpensRange_hom_ι),
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) φ.isoOpensRange.hom_inv_id).trans (Category.comp_id _))⟩
  have hmem : (StandardTorusAtlas.expPoint y).1 ≫ φ ∈ A.positivePart :=
    (PositiveAtlasSanity.mem_positivePart_iff A α _).mpr
      ⟨inversePartialMap φ, q, hg, hq, fun j => by rw [hq']; exact hpos j⟩
  refine ⟨⟨_, hmem⟩, funext fun j => ?_⟩
  rw [logChart_eq A α ⟨_, hmem⟩ (inversePartialMap φ) q hg hq j, hq']
  change Real.log (standardTorus.coordinateValue (pointAt _) j) = y j
  rw [StandardTorusAtlas.coordinateValue_pointAt, Units.val_mk0, Real.log_exp]

/-- **The chart `φ_α` of a regular chart is a bijection from the positive part onto `ℝⁿ`.**  Here
the chart `ψ_α` is regular, given by an open immersion of the torus, and the scheme is reduced
and separated. -/
theorem logChart_bijective_of_isOpenImmersion [IsReduced X] [X.IsSeparated] :
    Function.Bijective (A.logChart α) :=
  ⟨logChart_injective_of_toRationalMap_eq A α φ hφ,
    logChart_surjective_of_isOpenImmersion A α φ hφ⟩

end Regular

/-- Every chart `φ_α` of a regular positive atlas of a reduced separated scheme is a bijection
from the positive part onto `ℝⁿ`. -/
theorem logChart_bijective_of_isRegular {X : Scheme.{0}} [IrreducibleSpace X] [IsReduced X]
    [X.IsSeparated] {n : ℕ} (A : PositiveAtlas X n) (hA : A.IsRegular) (α : A.Index) :
    Function.Bijective (A.logChart α) := by
  obtain ⟨φ, _, hφ⟩ := hA α
  exact logChart_bijective_of_isOpenImmersion A α φ hφ

/-! ### Charts whose coordinates are regular functions -/

/-- When the inverse of a birational chart `ψ` of the torus is a morphism `f`, the morphism `f`
inverts the chart on the whole target of the chart. -/
theorem target_ι_comp_eq {X : Scheme.{0}} {n : ℕ} (ψ : (standardTorus n).PartialIso X)
    (f : X ⟶ standardTorus n) (hf : ψ.symm.toRationalMap = f.toRationalMap) :
    ψ.target.ι ≫ f = ψ.iso.inv ≫ ψ.source.ι := by
  obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hf
  have hWl' : W ≤ ψ.target := hWl
  have hWr' : W ≤ (⊤ : X.Opens) := hWr
  have hred : IsReduced ψ.target.toScheme :=
    isReduced_of_isOpenImmersion (ψ.iso.inv ≫ ψ.source.ι)
  have hdom : IsDominant (X.homOfLE hWl') := AlgebraicGeometry.Opens.isDominant_homOfLE hW hWl'
  refine ext_of_isDominant (ι := X.homOfLE hWl') ?_
  have e' : X.homOfLE hWl' ≫ ψ.iso.inv ≫ ψ.source.ι = X.homOfLE hWr' ≫ X.topIso.hom ≫ f := e
  rw [e']
  change X.homOfLE hWl' ≫ ψ.target.ι ≫ f = X.homOfLE hWr' ≫ (⊤ : X.Opens).ι ≫ f
  rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]

section Hom

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n) (α : A.Index)
  (f : X ⟶ standardTorus n) (hf : (A.chart α).symm.toRationalMap = f.toRationalMap)

include hf

/-- When the inverse of the chart `ψ_α` is a morphism `f : X ⟶ 𝔾_mⁿ`, every real point of the
torus with positive coordinates is the image under `f` of a real point of `X`: the chart is
defined at such a point, and `f` inverts the chart wherever the chart is defined. -/
theorem exists_comp_eq_of_coordinateValue_pos (t : Spec (.of ℝ) ⟶ standardTorus n)
    (ht : ∀ j, 0 < standardTorus.coordinateValue t j) : ∃ p : Spec (.of ℝ) ⟶ X, p ≫ f = t := by
  obtain ⟨x⟩ : Nonempty (Spec (.of ℝ)) := inferInstance
  obtain ⟨h, hx, hh⟩ := Scheme.RationalMap.mem_domain.mp
    (PositiveAtlasSanity.mem_domain_chart_of_coordinateValue_pos A α t ht x)
  obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hh
  have hWr' : W ≤ (A.chart α).source := hWr
  have e' : (standardTorus n).homOfLE hWl ≫ h.hom =
      (standardTorus n).homOfLE hWr' ≫ (A.chart α).iso.hom ≫ (A.chart α).target.ι := e
  have hdom : IsDominant ((standardTorus n).homOfLE hWl) :=
    AlgebraicGeometry.Opens.isDominant_homOfLE hW hWl
  have key : h.hom ≫ f = h.domain.ι := by
    refine ext_of_isDominant (ι := (standardTorus n).homOfLE hWl) ?_
    rw [reassoc_of% e', target_ι_comp_eq (A.chart α) f hf, Iso.hom_inv_id_assoc,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have hrange : Set.range t ⊆ Set.range h.domain.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim y x]
    exact hx
  refine ⟨IsOpenImmersion.lift h.domain.ι t hrange ≫ h.hom, ?_⟩
  rw [Category.assoc, key, IsOpenImmersion.lift_fac]

/-- When the inverse of the chart `ψ_α` is a morphism `f : X ⟶ 𝔾_mⁿ`, the chart `φ_α` sends a
positive point `p` to the logarithms of the coordinates of the real point `f(p)` of the torus. -/
theorem logChart_eq_of_hom (p : A.positivePart) (j : Fin n) :
    A.logChart α p j = Real.log (standardTorus.coordinateValue (p.1 ≫ f) j) := by
  obtain ⟨q, hq, hq'⟩ := f.exists_lift_toPartialMap p.1
  rw [logChart_eq A α p f.toPartialMap q hf.symm hq j, hq']

/-- When the inverse of the chart `ψ_α` is a morphism `f : X ⟶ 𝔾_mⁿ`, the chart `φ_α` is onto
`ℝⁿ`: the point of `X` over the point of the torus with coordinates `exp y₁, …, exp yₙ` is
positive and is sent to `y`. -/
theorem logChart_surjective_of_hom : Function.Surjective (A.logChart α) := fun y => by
  have hpos := (StandardTorusAtlas.mem_positivePart_tautAtlas_iff _).mp
    (StandardTorusAtlas.expPoint y).2
  obtain ⟨p, hp⟩ := exists_comp_eq_of_coordinateValue_pos A α f hf _ hpos
  refine ⟨⟨p, (PositiveAtlasSanity.mem_positivePart_iff_of_hom A α f hf p).mpr
    (by rw [hp]; exact hpos)⟩, funext fun j => ?_⟩
  rw [logChart_eq_of_hom A α f hf, hp]
  change Real.log (standardTorus.coordinateValue (pointAt _) j) = y j
  rw [StandardTorusAtlas.coordinateValue_pointAt, Units.val_mk0, Real.log_exp]

/-- When the inverse of the chart `ψ_α` is a monomorphism `f : X ⟶ 𝔾_mⁿ`, the chart `φ_α` is
one to one: a positive point is determined by its coordinates. -/
theorem logChart_injective_of_mono [Mono f] : Function.Injective (A.logChart α) :=
  fun p p' h => by
    refine Subtype.ext ((cancel_mono f).mp
      (StandardTorusAtlas.hom_ext_coordinateValue fun j => ?_))
    have hj := congrFun h j
    rw [logChart_eq_of_hom A α f hf, logChart_eq_of_hom A α f hf] at hj
    exact Real.log_injOn_pos
      ((PositiveAtlasSanity.mem_positivePart_iff_of_hom A α f hf p.1).mp p.2 j)
      ((PositiveAtlasSanity.mem_positivePart_iff_of_hom A α f hf p'.1).mp p'.2 j) hj

/-- **The chart `φ_α` is a bijection from the positive part onto `ℝⁿ`** when the coordinates of
the chart `ψ_α` embed `X` in the torus: the inverse of `ψ_α` is a monomorphism `f : X ⟶ 𝔾_mⁿ`,
for instance an open immersion.  The chart `ψ_α` itself need not be regular. -/
theorem logChart_bijective_of_mono [Mono f] : Function.Bijective (A.logChart α) :=
  ⟨logChart_injective_of_mono A α f hf, logChart_surjective_of_hom A α f hf⟩

end Hom

/-! ### The examples -/

/-- On the torus with the two charts `x` and `x⁻¹`, both charts `φ` are bijections from the
positive part onto `ℝⁿ`. -/
theorem logChart_invAtlas_bijective (n : ℕ) (b : Bool) :
    Function.Bijective ((PositiveAtlasSanity.invAtlas n).logChart b) :=
  logChart_bijective_of_isRegular _ (PositiveAtlasSanity.invAtlas_isRegular n) b

/-- The chart `φ` of the chart `x` of `𝔾_m¹` given only on `{1 + x ≠ 0}` is a bijection from the
positive part onto `ℝ`: the chart is regular, although it is not given on the whole torus. -/
theorem logChart_shrunkAtlas_bijective :
    Function.Bijective (PositiveAtlasSanity.shrunkAtlas.logChart ()) :=
  logChart_bijective_of_isRegular _ PositiveAtlasSanity.shrunkAtlas_isRegular ()

/-- On the open subscheme `{1 + x ≠ 0}` of `𝔾_m¹`, which is not a torus and whose chart is not
regular, the chart `φ` is a bijection from the positive part onto `ℝ`: the coordinate embeds the
subscheme in the torus. -/
theorem logChart_openAtlas_bijective :
    Function.Bijective (PositiveAtlasSanity.openAtlas.logChart ()) :=
  logChart_bijective_of_mono PositiveAtlasSanity.openAtlas () openU.ι rfl

/-- On the open subscheme `{1 + x ≠ 0}` of `𝔾_m¹` the chart `φ` sends a positive point to the
logarithm of its coordinate in the torus. -/
theorem logChart_openAtlas (p : PositiveAtlasSanity.openAtlas.positivePart) :
    PositiveAtlasSanity.openAtlas.logChart () p 0 =
      Real.log (standardTorus.coordinateValue (p.1 ≫ openU.ι) 0) :=
  logChart_eq_of_hom PositiveAtlasSanity.openAtlas () openU.ι rfl p 0

/-! ### The charts `c x` of the multiplicative group -/

/-- The coordinate of a real point `p` of `𝔾_m¹` in the chart `c x` is `c` times its
coordinate. -/
theorem coordinateValue_comp_specIso_translationRingAut_inv (c : {c : ℚ // 0 < c})
    (p : Spec (.of ℝ) ⟶ standardTorus 1) :
    standardTorus.coordinateValue
        (p ≫ (StandardTorusAtlas.specIso (StandardTorusAtlas.translationRingAut c)).inv) 0 =
      (c : ℚ) * standardTorus.coordinateValue p 0 := by
  change PositiveAtlasSanity.evalPoint
      (p ≫ (StandardTorusAtlas.specIso (StandardTorusAtlas.translationRingAut c)).inv) _ =
    (c : ℚ) * PositiveAtlasSanity.evalPoint p _
  have h : AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) ((c : ℚ) * 1) =
      (c : ℚ) • AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ) := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul]
  rw [StandardTorusAtlas.specIso_inv, PositiveAtlasSanity.evalPoint_comp_specMap,
    RingHom.comp_apply, RingHom.coe_coe, StandardTorusAtlas.translationRingAut_single,
    Finsupp.single_eq_same, zpow_one, h, map_rat_smul, Rat.smul_def]

/-- The positive part of `𝔾_m¹` with the charts `c x`, for the positive rational numbers `c`, is
the set of the real points with a positive coordinate. -/
theorem mem_positivePart_translationAtlas_iff (p : Spec (.of ℝ) ⟶ standardTorus 1) :
    p ∈ StandardTorusAtlas.translationAtlas.positivePart ↔
      0 < standardTorus.coordinateValue p 0 := by
  rw [PositiveAtlasSanity.mem_positivePart_iff_of_hom StandardTorusAtlas.translationAtlas
    (1 : {c : ℚ // 0 < c})
    (StandardTorusAtlas.specIso (StandardTorusAtlas.translationRingAut 1)).inv
    (Scheme.PartialIso.toRationalMap_ofIso_symm _)]
  have h1 := coordinateValue_comp_specIso_translationRingAut_inv 1 p
  rw [show (((1 : {c : ℚ // 0 < c}) : ℚ) : ℝ) = 1 by norm_num, one_mul] at h1
  constructor
  · intro h
    rw [← h1]
    exact h 0
  · intro h j
    rw [Subsingleton.elim j 0, h1]
    exact h

/-- In the chart `c x` of `𝔾_m¹` the chart `φ` is the chart `φ` of `x` moved by `log c`: the
transition between two charts of this atlas is a translation of `ℝ`. -/
theorem logChart_translationAtlas (c : {c : ℚ // 0 < c})
    (p : StandardTorusAtlas.translationAtlas.positivePart) :
    StandardTorusAtlas.translationAtlas.logChart c p 0 =
      Real.log (c : ℚ) + Real.log (standardTorus.coordinateValue p.1 0) := by
  rw [logChart_eq_of_hom StandardTorusAtlas.translationAtlas c
    (StandardTorusAtlas.specIso (StandardTorusAtlas.translationRingAut c)).inv
    (Scheme.PartialIso.toRationalMap_ofIso_symm _),
    coordinateValue_comp_specIso_translationRingAut_inv,
    Real.log_mul (by exact_mod_cast c.2.ne')
      ((mem_positivePart_translationAtlas_iff p.1).mp p.2).ne']

/-- The charts `φ` of the coordinates `2x` and `x` of `𝔾_m¹` are different maps: at the positive
point `x = 1` their values differ by `log 2`. -/
theorem exists_logChart_translationAtlas_sub_eq :
    ∃ p : StandardTorusAtlas.translationAtlas.positivePart,
      StandardTorusAtlas.translationAtlas.logChart (⟨2, two_pos⟩ : {c : ℚ // 0 < c}) p 0 -
        StandardTorusAtlas.translationAtlas.logChart (⟨1, one_pos⟩ : {c : ℚ // 0 < c}) p 0 =
          Real.log 2 := by
  refine ⟨⟨pointAt fun _ => 1, (mem_positivePart_translationAtlas_iff _).mpr ?_⟩, ?_⟩
  · rw [StandardTorusAtlas.coordinateValue_pointAt]
    exact one_pos
  · rw [logChart_translationAtlas, logChart_translationAtlas]
    simp

/-- Every chart `φ` of the atlas of the charts `c x` is a bijection from the positive part of
`𝔾_m¹` onto `ℝ`. -/
theorem logChart_translationAtlas_bijective (c : {c : ℚ // 0 < c}) :
    Function.Bijective (StandardTorusAtlas.translationAtlas.logChart c) :=
  logChart_bijective_of_mono StandardTorusAtlas.translationAtlas c
    (StandardTorusAtlas.specIso (StandardTorusAtlas.translationRingAut c)).inv
    (Scheme.PartialIso.toRationalMap_ofIso_symm _)

end LogChartSanity

end

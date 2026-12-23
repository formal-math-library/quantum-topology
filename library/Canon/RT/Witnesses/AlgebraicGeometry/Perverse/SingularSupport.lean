import Canon.AlgebraicGeometry.Perverse.SingularSupport
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

open CategoryTheory AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport

section UnitOrbit

variable (m : ℕ) (P : ∀ R : CommRingCat.{0}, (Fin m → R) → Prop)

/-- The objects of the action groupoid of `Rˣ` on the vectors `v : R^m` with `P v`. -/
structure UnitOrbitObj (R : CommRingCat.{0}) where
  /-- The vector. -/
  vec : Fin m → R
  /-- The vector satisfies `P`. -/
  prop : P R vec

variable {m P}

/-- The action groupoid of `Rˣ` on `{v : R^m | P v}`; a morphism `v ⟶ w` is a unit
`c` with `c v = w`. -/
instance (R : CommRingCat.{0}) : Groupoid (UnitOrbitObj m P R) where
  Hom v w := {c : Rˣ // ∀ i, (c : R) * v.vec i = w.vec i}
  id v := ⟨1, fun i => one_mul _⟩
  comp f g := ⟨g.1 * f.1, fun i => by rw [Units.val_mul, mul_assoc, f.2, g.2]⟩
  id_comp f := Subtype.ext (mul_one _)
  comp_id f := Subtype.ext (one_mul _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _).symm
  inv f := ⟨f.1⁻¹, fun i => by rw [← f.2 i, ← mul_assoc, Units.inv_mul, one_mul]⟩
  inv_comp f := Subtype.ext (mul_inv_cancel _)
  comp_inv f := Subtype.ext (inv_mul_cancel _)

/-- The underlying unit of a morphism of `UnitOrbitObj`. -/
theorem unitOrbit_hom_val_id {R : CommRingCat.{0}} (v : UnitOrbitObj m P R) :
    (𝟙 v : v ⟶ v).1 = 1 := rfl

variable (hP : ∀ {R R' : CommRingCat.{0}} (φ : R ⟶ R') (v : Fin m → R), P R v → P R' (φ.hom ∘ v))

/-- Base change of the action groupoid along a ring map `φ : R ⟶ R'`. -/
def unitOrbitMap {R R' : CommRingCat.{0}} (φ : R ⟶ R') :
    UnitOrbitObj m P R ⥤ UnitOrbitObj m P R' where
  obj v := ⟨φ.hom ∘ v.vec, hP φ v.vec v.prop⟩
  map f := ⟨Units.map φ.hom.toMonoidHom f.1, fun i => by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Function.comp_apply,
      ← map_mul, f.2 i]⟩
  map_id _ := Subtype.ext (map_one _)
  map_comp _ _ := Subtype.ext (map_mul _ _ _)

/-- The action prestack `R ↦ [{v : R^m | P v} / Rˣ]`. -/
def unitOrbitPrestack : CommRingCat.{0} ⥤ Grpd.{0, 0} where
  obj R := Grpd.of (UnitOrbitObj m P R)
  map φ := unitOrbitMap hP φ
  map_id _ := rfl
  map_comp _ _ := rfl

variable {P' : ∀ R : CommRingCat.{0}, (Fin m → R) → Prop}
  (hP' : ∀ {R R' : CommRingCat.{0}} (φ : R ⟶ R') (v : Fin m → R), P' R v → P' R' (φ.hom ∘ v))
  (hPP' : ∀ (R : CommRingCat.{0}) (v : Fin m → R), P R v → P' R v)

/-- The inclusion of action prestacks for `P → P'`. -/
def unitOrbitIncl : unitOrbitPrestack hP ⟶ unitOrbitPrestack hP' where
  app R :=
    { obj := fun v => (⟨v.vec, hPP' R v.vec v.prop⟩ : UnitOrbitObj m P' R)
      map := fun f => ⟨f.1, f.2⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  naturality _ _ _ := rfl

end UnitOrbit

/-- `v` is unimodular, `Σ R vᵢ = R` (`v` vanishes nowhere on `Spec R`). -/
def Unimodular (m : ℕ) (R : CommRingCat.{0}) (v : Fin m → R) : Prop :=
  Ideal.span (Set.range v) = ⊤

/-- Unimodularity is preserved by ring maps. -/
theorem unimodular_map {m : ℕ} {R R' : CommRingCat.{0}} (φ : R ⟶ R') (v : Fin m → R)
    (hv : Unimodular m R v) : Unimodular m R' (φ.hom ∘ v) := by
  unfold Unimodular at *
  rw [Set.range_comp, ← Ideal.map_span, hv, Ideal.map_top]

/-- An open embedding of prestacks `j : U ⟶ Z` on affine schemes: fully faithful on `R`-points
(a monomorphism), and for every `R`-point `x` of `Z` there is an open `V ⊆ Spec R` such that,
for every `φ : R ⟶ R'`, the pulled-back point `(Z.map φ).obj x` lies in the essential image of
`U` exactly when `Spec φ` factors through `V` (the fibre of `j` over `x` is the open subscheme
`V`). -/
def IsOpenEmbedding : MorphismProperty (CommRingCat.{0} ⥤ Grpd.{0, 0}) := fun U Z j =>
  (∀ R, (j.app R).Full ∧ (j.app R).Faithful) ∧
  ∀ (R : CommRingCat.{0}) (x : Z.obj R), ∃ V : Set (PrimeSpectrum R), IsOpen V ∧
    ∀ (R' : CommRingCat.{0}) (φ : R ⟶ R'),
      (∃ u : U.obj R', Nonempty ((j.app R').obj u ≅ (Z.map φ).obj x)) ↔
        Set.range (PrimeSpectrum.comap φ.hom) ⊆ V

/-- The topology of pointwise jointly surjective families on prestacks: `S` covers `Z` when every
`R`-point of every `T ⟶ Z` lifts along some `h : W ⟶ T` with `h ≫ g ∈ S`. -/
def pointwiseTopology : GrothendieckTopology (CommRingCat.{0} ⥤ Grpd.{0, 0}) where
  sieves Z S := ∀ ⦃T⦄ (g : T ⟶ Z) (R : CommRingCat.{0}) (t : T.obj R),
    ∃ (W : CommRingCat.{0} ⥤ Grpd.{0, 0}) (h : W ⟶ T) (w : W.obj R), S (h ≫ g) ∧
      (h.app R).obj w = t
  top_mem' _ T _ _ t := ⟨T, 𝟙 T, t, trivial, rfl⟩
  pullback_stable' _ _ _ g hS _ g' R t := by
    obtain ⟨W, h, w, hW, hw⟩ := hS (g' ≫ g) R t
    exact ⟨W, h, w, by simpa [Sieve.pullback_apply] using hW, hw⟩
  transitive' _ _ hS S' hS' _ g R t := by
    obtain ⟨W, h, w, hW, hw⟩ := hS g R t
    obtain ⟨W', h', w', hW', hw'⟩ := hS' hW (𝟙 W) R w
    refine ⟨W', h' ≫ h, w', ?_, ?_⟩
    · simpa [Sieve.pullback_apply, Category.assoc] using hW'
    · rw [← hw, ← hw']; rfl

/-- `[𝔸^{n+1} / 𝔾_m]`, the prestack `R ↦ [R^{n+1} / Rˣ]`. -/
def affineQuotient (n : ℕ) : CommRingCat.{0} ⥤ Grpd.{0, 0} :=
  unitOrbitPrestack (m := n + 1) (P := fun _ _ => True) (fun _ _ _ => trivial)

/-- `[(𝔸^{n+1} ∖ 0) / 𝔾_m]`, the prestack of unimodular vectors modulo units, whose
stackification is `ℙⁿ = P(𝔸^{n+1})`. -/
def projectiveQuotient (n : ℕ) : CommRingCat.{0} ⥤ Grpd.{0, 0} :=
  unitOrbitPrestack (m := n + 1) (P := Unimodular (n + 1))
    (fun φ v hv => unimodular_map φ v hv)

/-- The inclusion `P(E) ⟶ E/𝔾_m` for `E = 𝔸^{n+1}`. -/
def projectiveIncl (n : ℕ) : projectiveQuotient n ⟶ affineQuotient n :=
  unitOrbitIncl (m := n + 1) (P := Unimodular (n + 1)) (P' := fun _ _ => True)
    (fun φ v hv => unimodular_map φ v hv) (fun _ _ _ => trivial) (fun _ _ _ => trivial)

/-- `P(E) ⟶ E/𝔾_m` is an open embedding: its fibre over `x ∈ R^{n+1}` is `⋃ᵢ D(xᵢ) ⊆ Spec R`,
since `φ(x)` is unimodular exactly when no prime of `R'` contains all `φ(xᵢ)`. -/
theorem isOpenEmbedding_projectiveIncl (n : ℕ) : IsOpenEmbedding (projectiveIncl n) := by
  refine ⟨fun R => ⟨⟨fun {v w} f => ⟨⟨f.1, fun i => f.2 i⟩, rfl⟩⟩, ⟨fun {v w} f g h => ?_⟩⟩, ?_⟩
  · exact Subtype.ext (congrArg Subtype.val h)
  intro R x
  refine ⟨⋃ i, (PrimeSpectrum.basicOpen (x.vec i) : Set (PrimeSpectrum R)),
    isOpen_iUnion fun i => (PrimeSpectrum.basicOpen (x.vec i)).isOpen, fun R' φ => ?_⟩
  constructor
  · rintro ⟨u, ⟨e⟩⟩ _ ⟨q, rfl⟩
    by_contra hq
    simp only [Set.mem_iUnion, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_exists,
      not_not, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hq
    have hu : Ideal.span (Set.range u.vec) ≤ q.asIdeal := Ideal.span_le.2 <| by
      rintro _ ⟨i, rfl⟩
      have hi : (e.hom.1 : R') * u.vec i = φ.hom (x.vec i) := e.hom.2 i
      have : u.vec i = ((e.hom.1⁻¹ : R'ˣ) : R') * φ.hom (x.vec i) := by
        rw [← hi, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact q.asIdeal.mul_mem_left _ (hq i)
    exact q.isPrime.ne_top (top_le_iff.1 (u.prop ▸ hu))
  · intro h
    have hu : Unimodular (n + 1) R' (φ.hom ∘ x.vec) := by
      by_contra hne
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h ⟨⟨M, hM.isPrime⟩, rfl⟩)
      exact hi (hIM (Ideal.subset_span ⟨i, rfl⟩))
    exact ⟨⟨φ.hom ∘ x.vec, hu⟩, ⟨Iso.refl _⟩⟩

/-- The models `P(E) ⟶ E/𝔾_m` of AGKRRV §19 for the trivial bundles `E = 𝔸^{n+1}` over
`Spec ℤ` (`n : ℕ`), in prestacks in groupoids on affine schemes, with the open embeddings that
are fully faithful with open fibres and the topology of pointwise jointly surjective families.
See more: agkrrv-restricted-variation, §19, unnumbered, prose.
Catalogue: rt-def-contractive-open-embedding. -/
def projectiveModels : ContractiveModels.{0} (CommRingCat.{0} ⥤ Grpd.{0, 0}) where
  openEmbedding := IsOpenEmbedding
  topology := pointwiseTopology
  Bundle := ℕ
  quotient := affineQuotient
  projectivization := projectiveQuotient
  incl := projectiveIncl
  openEmbedding_incl := isOpenEmbedding_projectiveIncl

end RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport


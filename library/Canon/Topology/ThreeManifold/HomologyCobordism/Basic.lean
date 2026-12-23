import Canon.Topology.ThreeManifold.HomologySphere.FiniteType
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section

open Set CategoryTheory AlgebraicTopology Topology unitInterval
open scoped Manifold ContDiff

namespace HomologyCobordism

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF)
  (F : Type) [TopologicalSpace F] [ChartedSpace HF F]

/-- `∂(Σ × [0,1]) = Σ × {0, 1} ∪ ∂Σ × [0,1]`, as a subset of `Σ × [0,1]`; `∂Σ` is the boundary
`IF.boundary F` of the surface for its model.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-homology-cobordism. -/
def cylinderBoundary : Set (F × I) := {p | p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ IF.boundary F}

variable {IF F}

/-- The bottom `x ↦ (x, 0)` of `∂(Σ × [0,1])`.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-homology-cobordism. -/
def cylinderBottom : C(F, cylinderBoundary IF F) :=
  ⟨fun x => ⟨(x, 0), Or.inl rfl⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The top `x ↦ (x, 1)` of `∂(Σ × [0,1])`.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-homology-cobordism. -/
def cylinderTop : C(F, cylinderBoundary IF F) :=
  ⟨fun x => ⟨(x, 1), Or.inr (Or.inl rfl)⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

end HomologyCobordism

open HomologyCobordism in
/-- A homology cobordism `(C, φ)` of `Σ`: a smooth compact oriented 3-manifold `C` on the product
model `IF.prod (𝓡∂ 1)` and an embedding `φ : ∂(Σ × [0,1]) → C` onto the boundary of `C` whose ends
`i_ε = φ(·, ε)` are isomorphisms on `H₁(·; ℤ)` and on `H₀`.

This follows the definition in habiro-claspers, §8.5, p. 77, together with the general
conventions of §1.1, p. 6.

* `Σ` is a smooth second countable surface `F` and `o` is a smooth orientation
  (`ManifoldOrientation`) of the product `F × [0,1]` on the model `IF.prod (𝓡∂ 1)`. The source
  orients the surface (p. 77); that the parameter is an orientation of the product is a
  convention of this library; no sentence of the sources quoted settles it.
* The carrier is a smooth manifold on the same model, compact, Hausdorff and second countable,
  with a smooth orientation. Its boundary is the boundary for that model
  (`ModelWithCorners.boundary`), corners included. That the corners of `Σ × [0,1]` are kept is a
  convention of this library; no sentence of the sources quoted settles it.
* `exists_collar` is the clause "orientation-preserving diffeomorphism φ": `φ` extends to a map
  `c` that is a diffeomorphism from an open neighbourhood `U` of the whole of `∂(Σ × [0,1])` in
  `Σ × [0,1]` onto an open subset of `C` (smooth on `U`, with a smooth inverse `g` on the image),
  and `c` carries every smooth oriented cube chart of `o` lying in `U` to a smooth oriented cube
  chart of `C`. Where the boundary has no corners this is the printed diffeomorphism of the
  boundaries together with a collar. The treatment of the crease `∂Σ × {0,1}`, where
  `∂(Σ × [0,1])` is not a smooth manifold, is a convention of this library; no sentence of the
  sources quoted settles it.

Differences from the source: (1) The source asks for isomorphisms on the first homology groups;
this structure also asks for them on `H₀` (the source's manifolds are connected, §1.1, p. 6;
connectedness is not otherwise asked here). (2) `Σ` is not asked to be compact or connected (the
source's `Σ` is, p. 77). (3) Second countability of the carrier is asked (the oriented cube
charts need it; for a compact manifold on a second countable model it follows from
compactness).

With equivalences taken to be diffeomorphisms (`HomologyCobordism.setoid`), a merely continuous
`φ` appears not to be compatible with the laws of `HomologyCobordismMonoid` (two mapping
cylinders of the identity whose parametrisations differ by a homeomorphism of `Σ` that is not
smooth would not be equivalent); this is not proved in this library.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-homology-cobordism. -/
structure HomologyCobordism {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [FiniteDimensional ℝ EF] {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
    (F : Type) [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
    (o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)) where
  /-- The underlying space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (ModelProd HF (EuclideanHalfSpace 1)) carrier]
  /-- The smooth structure. -/
  [isManifold : IsManifold (IF.prod (𝓡∂ 1)) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  [secondCountableTopology : SecondCountableTopology carrier]
  /-- The orientation. -/
  orientation : ManifoldOrientation (IF.prod (𝓡∂ 1)) carrier
  /-- The boundary parametrisation `φ`. -/
  boundaryMap : C(cylinderBoundary IF F, carrier)
  /-- `φ` is an embedding. -/
  isEmbedding_boundaryMap : IsEmbedding boundaryMap
  /-- `φ` is onto the boundary of `C`. -/
  range_boundaryMap : range boundaryMap = (IF.prod (𝓡∂ 1)).boundary carrier
  /-- `i₀` induces isomorphisms on `H₀` and `H₁`. -/
  isIso_bottom : ∀ n ≤ 1, IsIso ((boundaryMap.comp cylinderBottom).homologyMap n)
  /-- `i₁` induces isomorphisms on `H₀` and `H₁`. -/
  isIso_top : ∀ n ≤ 1, IsIso ((boundaryMap.comp cylinderTop).homologyMap n)
  /-- `φ` is an orientation-preserving diffeomorphism: it extends to a diffeomorphism `c` from an
  open neighbourhood `U` of `∂(Σ × [0,1])` onto an open subset of `C`, with inverse `g`, carrying
  the smooth oriented cube charts of `o` in `U` to smooth oriented cube charts of `C`. -/
  exists_collar : ∃ (U : Set (F × I)) (c : F × I → carrier) (g : carrier → F × I),
    IsOpen U ∧ cylinderBoundary IF F ⊆ U ∧ IsOpen (c '' U) ∧
    ContMDiffOn (IF.prod (𝓡∂ 1)) (IF.prod (𝓡∂ 1)) ∞ c U ∧
    ContMDiffOn (IF.prod (𝓡∂ 1)) (IF.prod (𝓡∂ 1)) ∞ g (c '' U) ∧
    (∀ p ∈ U, g (c p) = p) ∧
    (∀ p : cylinderBoundary IF F, c p = boundaryMap p) ∧
    ∀ β ∈ SkeinCube.orientedCharts o, range β ⊆ U → ∀ β' : C(SkeinCube, carrier),
      (∀ q, β' q = c (β q)) → β' ∈ SkeinCube.orientedCharts orientation

attribute [instance] HomologyCobordism.topologicalSpace HomologyCobordism.chartedSpace
  HomologyCobordism.isManifold HomologyCobordism.compactSpace HomologyCobordism.t2Space
  HomologyCobordism.secondCountableTopology

namespace HomologyCobordism

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
  {o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)}

/-- The underlying space of a homology cobordism.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-homology-cobordism. -/
instance : CoeSort (HomologyCobordism F o) Type := ⟨carrier⟩

/-- The bottom embedding `i₀ : Σ ≅ Σ × {0} ↪ C`.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-homology-cobordism. -/
abbrev bottom (C : HomologyCobordism F o) : C(F, C) := C.boundaryMap.comp cylinderBottom

/-- The top embedding `i₁ : Σ ≅ Σ × {1} ↪ C`.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-homology-cobordism. -/
abbrev top (C : HomologyCobordism F o) : C(F, C) := C.boundaryMap.comp cylinderTop

/-- `C` is homologically trivial (a homology cylinder): `(i₁)⁻¹_* (i₀)_* = id` on `H₁(Σ; ℤ)`.
See more: habiro-claspers, §8.5, p. 77, prose.
See more: ohtsuki-problems-invariants, §10.3.1, prose.
See more: habiro-unified-wrt, §16.4, unnumbered, prose.
Catalogue: qt-def-homology-cylinder. -/
def IsHomologicallyTrivial (C : HomologyCobordism F o) : Prop :=
  haveI : IsIso (C.top.homologyMap 1) := C.isIso_top 1 le_rfl
  C.bottom.homologyMap 1 ≫ inv (C.top.homologyMap 1) = 𝟙 _

/-- Equivalence: an orientation-preserving diffeomorphism `Φ : C ≅ C'` with `φ' = Φ ∘ φ`, as in
the definition of equivalence of homology cobordisms in habiro-claspers, §8.5, p. 77.
Orientation-preserving: `Φ` carries the smooth oriented cube charts of `C` exactly onto those of
`C'` (`β` is one of `C` if and only if `Φ ∘ β` is one of `C'`).
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-equivalence-of-homology-cobordisms. -/
instance setoid : Setoid (HomologyCobordism F o) where
  r C D := ∃ Φ : Diffeomorph (IF.prod (𝓡∂ 1)) (IF.prod (𝓡∂ 1)) C D ∞,
    (∀ β : C(SkeinCube, C), β ∈ SkeinCube.orientedCharts C.orientation ↔
      (Φ.toHomeomorph : C(C, D)).comp β ∈ SkeinCube.orientedCharts D.orientation)
    ∧ ∀ p, D.boundaryMap p = Φ (C.boundaryMap p)
  iseqv :=
    { refl C := ⟨Diffeomorph.refl _ _ _, fun β => by
        rw [show ((Diffeomorph.refl (IF.prod (𝓡∂ 1)) C ∞).toHomeomorph : C(C, C)).comp β = β from
          ContinuousMap.ext fun _ => rfl], fun _ => rfl⟩
      symm := fun {C D} ⟨Φ, hΦ, hm⟩ => ⟨Φ.symm, fun β => by
        rw [hΦ, show (Φ.toHomeomorph : C(C, D)).comp ((Φ.symm.toHomeomorph : C(D, C)).comp β) = β
          from ContinuousMap.ext fun p => Φ.apply_symm_apply _],
        fun p => by rw [hm p, Φ.symm_apply_apply]⟩
      trans := fun {C D E} ⟨Φ₁, h₁, m₁⟩ ⟨Φ₂, h₂, m₂⟩ => ⟨Φ₁.trans Φ₂, fun β => by
        rw [h₁ β, h₂, show ((Φ₁.trans Φ₂).toHomeomorph : C(C, E)).comp β =
          (Φ₂.toHomeomorph : C(D, E)).comp ((Φ₁.toHomeomorph : C(C, D)).comp β) from
          ContinuousMap.ext fun _ => rfl],
        fun p => by rw [m₂, m₁]; rfl⟩ }

/-- `D = C₁C₂`, the bottom of `C₁` pasted to the top of `C₂`: embeddings `i, j` of `C₁, C₂`
covering `D`, meeting exactly in `i(i₀(z)) = j(i₁(z))`, with `φ_D(x, t) = j(φ₂(x, 2t))` for `t ≤ ½`
and `φ_D(x, t) = i(φ₁(x, 2t - 1))` for `t ≥ ½`, both preserving orientation. This reads the
definition of the composition in habiro-claspers, §8.5, p. 77; every clause here is a reading of
that one sentence. The embeddings `i`, `j` are continuous (the smooth structure of `D` across the
seam is not fixed by the pasting), and "preserving orientation" is read for a continuous
embedding as elsewhere in this library: the composite of `i` (of `j`) with a smooth oriented
cube chart of `C₁` (of `C₂`) is compared, via `isotopicBalls`, with the smooth oriented cube
charts of `D`; a convention of this library; no sentence of the sources quoted settles it.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-con-composition-of-homology-cobordisms. -/
def IsComposition (C₁ C₂ D : HomologyCobordism F o) : Prop :=
  ∃ (i : C(C₁, D)) (j : C(C₂, D)), IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
    (∀ x y, i x = j y ↔ ∃ z, x = C₁.bottom z ∧ y = C₂.top z) ∧
    (∀ p q : cylinderBoundary IF F, ((q : F × I).1 = (p : F × I).1 ∧
        ((q : F × I).2 : ℝ) = 2 * ((p : F × I).2 : ℝ) - 1) →
      D.boundaryMap p = i (C₁.boundaryMap q)) ∧
    (∀ p q : cylinderBoundary IF F, ((q : F × I).1 = (p : F × I).1 ∧
        ((q : F × I).2 : ℝ) = 2 * ((p : F × I).2 : ℝ)) →
      D.boundaryMap p = j (C₂.boundaryMap q)) ∧
    (∀ β ∈ SkeinCube.orientedCharts C₁.orientation,
      ∃ β' ∈ SkeinCube.orientedCharts D.orientation, i.comp β ∈ isotopicBalls D β') ∧
    ∀ β ∈ SkeinCube.orientedCharts C₂.orientation,
      ∃ β' ∈ SkeinCube.orientedCharts D.orientation, j.comp β ∈ isotopicBalls D β'

/-- `C` is the mapping cylinder `M_h` of a self-homeomorphism `h` of `Σ`: a diffeomorphism
`Ψ : Σ × [0,1] ≅ C` carrying the smooth oriented cube charts of `o` to smooth oriented cube charts
of `C`, with `φ(x, 0) = Ψ(h x, 0)` and `φ = Ψ` elsewhere on `∂(Σ × [0,1])`. `M_id` is `1_Σ`.
Mapping cylinders are introduced in habiro-claspers, §8.5, p. 79. The construction is not
printed there, and every clause here is an interpretation of it.

Note, a difference from the source: `h` is a homeomorphism here, and in the source it is a
diffeomorphism. The relation can hold only for an `h` that fixes `∂Σ` and that `Ψ` and the smooth
extension of `φ` make smooth.
See more: habiro-claspers, §8.5, p. 79, prose.
Catalogue: qt-con-mapping-cylinder-4. -/
def IsMappingCylinder (h : F ≃ₜ F) (C : HomologyCobordism F o) : Prop :=
  ∃ Ψ : Diffeomorph (IF.prod (𝓡∂ 1)) (IF.prod (𝓡∂ 1)) (F × I) C ∞,
    (∀ β ∈ SkeinCube.orientedCharts o,
      (Ψ.toHomeomorph : C(F × I, C)).comp β ∈ SkeinCube.orientedCharts C.orientation) ∧
    (∀ x, C.bottom x = Ψ (h x, 0)) ∧ ∀ p : cylinderBoundary IF F, (p : F × I).2 ≠ 0 →
      C.boundaryMap p = Ψ (p : F × I)

end HomologyCobordism

/-- The monoid `C(Σ)` of classes of homology cobordisms: `[C₁][C₂]` is the class of every `C₁C₂`,
and the unit is the class of every `1_Σ`. The existence of compositions and of `1_Σ` is carried as
laws. This follows the definition in habiro-claspers, §8.5, p. 77.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-monoid-c-of-equivalence-classes-of-homology-cobordisms. -/
structure HomologyCobordismMonoid {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [FiniteDimensional ℝ EF] {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
    (F : Type) [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
    (o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)) where
  /-- The monoid structure. -/
  toMonoid : Monoid (Quotient (HomologyCobordism.setoid (F := F) (o := o)))
  exists_isComposition : ∀ C₁ C₂ : HomologyCobordism F o, ∃ D, C₁.IsComposition C₂ D
  mul_eq : ∀ C₁ C₂ D : HomologyCobordism F o, C₁.IsComposition C₂ D →
    toMonoid.mul (Quotient.mk _ C₁) (Quotient.mk _ C₂) = Quotient.mk _ D
  exists_isMappingCylinder_refl : ∃ C : HomologyCobordism F o, C.IsMappingCylinder (.refl F)
  one_eq : ∀ C : HomologyCobordism F o, C.IsMappingCylinder (.refl F) →
    toMonoid.one = Quotient.mk _ C

namespace HomologyCobordismMonoid

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
  {o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)}
  (M : HomologyCobordismMonoid F o)

/-- The underlying set `C(Σ)`: equivalence classes of homology cobordisms.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-monoid-c-of-equivalence-classes-of-homology-cobordisms. -/
def Elem (_M : HomologyCobordismMonoid F o) : Type _ :=
  Quotient (HomologyCobordism.setoid (F := F) (o := o))

/-- The monoid structure of `C(Σ)`.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-monoid-c-of-equivalence-classes-of-homology-cobordisms. -/
instance : Monoid M.Elem := M.toMonoid

/-- `C₁(Σ)`: the classes of homologically trivial cobordisms, a submonoid.
See more: habiro-claspers, §8.5, p. 77, prose.
Catalogue: qt-def-submonoid-c1-of-homologically-trivial-cobordisms. -/
def homologicallyTrivial : Submonoid M.Elem :=
  have key (C : HomologyCobordism F o) :
      C.IsHomologicallyTrivial ↔ C.bottom.homologyMap 1 = C.top.homologyMap 1 := by
    have := C.isIso_top 1 le_rfl
    rw [HomologyCobordism.IsHomologicallyTrivial, IsIso.comp_inv_eq, Category.id_comp]
  have hc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(X, Y)) (g : C(Y, Z)) : (g.comp f).homologyMap 1 = f.homologyMap 1 ≫ g.homologyMap 1 :=
    Functor.map_comp _ (TopCat.ofHom f) (TopCat.ofHom g)
  { carrier := {x | ∃ C : HomologyCobordism F o, Quotient.mk _ C = x ∧ C.IsHomologicallyTrivial}
    mul_mem' := by
      rintro _ _ ⟨C₁, rfl, h₁⟩ ⟨C₂, rfl, h₂⟩
      obtain ⟨D, hD⟩ := M.exists_isComposition C₁ C₂
      refine ⟨D, (M.mul_eq C₁ C₂ D hD).symm, ?_⟩
      obtain ⟨i, j, -, -, -, hij, hi, hj, -, -⟩ := hD
      have eb : D.bottom = j.comp C₂.bottom :=
        ContinuousMap.ext fun x => hj (HomologyCobordism.cylinderBottom x)
          (HomologyCobordism.cylinderBottom x)
          ⟨rfl, by show ((0 : I) : ℝ) = 2 * ((0 : I) : ℝ); norm_num⟩
      have et : D.top = i.comp C₁.top :=
        ContinuousMap.ext fun x => hi (HomologyCobordism.cylinderTop x)
          (HomologyCobordism.cylinderTop x)
          ⟨rfl, by show ((1 : I) : ℝ) = 2 * ((1 : I) : ℝ) - 1; norm_num⟩
      have eg : j.comp C₂.top = i.comp C₁.bottom :=
        ContinuousMap.ext fun z => ((hij _ _).2 ⟨z, rfl, rfl⟩).symm
      rw [key] at h₁ h₂ ⊢
      rw [eb, et, hc, h₂, ← hc, eg, hc, h₁, ← hc]
    one_mem' := by
      obtain ⟨C, hC⟩ := M.exists_isMappingCylinder_refl
      refine ⟨C, (M.one_eq C hC).symm, ?_⟩
      obtain ⟨Ψ, -, h0, h1⟩ := hC
      rw [key]
      exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom C.bottom) (g := TopCat.ofHom C.top)
        { toFun := fun tx => Ψ tx.swap, continuous_toFun := Ψ.continuous.comp continuous_swap
          map_zero_left := fun x => (h0 x).symm
          map_one_left := fun x => (h1 (HomologyCobordism.cylinderTop x)
            (fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val h))).symm }
        (AddCommGrpCat.of (ULift ℤ)) 1 }

end HomologyCobordismMonoid

section HomologyCylinders

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  (F : Type) [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
  (o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I))

/-- A homology cylinder over `F`: a homologically trivial homology cobordism of `F`. See
habiro-unified-wrt, §16.4, p. 63 (where [15] is habiro-claspers), and
ohtsuki-problems-invariants, p. 524.

This is not a second carrier. It is the part of `HomologyCobordism F o` cut out by
`HomologyCobordism.IsHomologicallyTrivial`. Here the boundary is parameterised by
`∂(F × [0,1])`, the ends are isomorphisms on `H₀` and `H₁`, and `∂F` is the boundary of the smooth
surface. The form with the boundary pinched along `∂F`, over a topological `Σ_{g,1}`, is
`HomologyCylinder`.
See more: habiro-unified-wrt, §16.4, unnumbered, prose.
Catalogue: qt-def-monoid-of-homology-cylinders-over-g-1. -/
def HomologyCobordism.Cylinder : Type _ := {C : HomologyCobordism F o // C.IsHomologicallyTrivial}

variable {F o}

/-- Equivalence of homology cylinders: equivalence of the underlying homology cobordisms.
See more: habiro-unified-wrt, §16.4, unnumbered, prose.
Catalogue: qt-def-monoid-of-homology-cylinders-over-g-1. -/
instance HomologyCobordism.Cylinder.setoid : Setoid (HomologyCobordism.Cylinder F o) :=
  Setoid.comap Subtype.val HomologyCobordism.setoid

/-- `D` is `C` stacked above `C'`: the underlying cobordism of `D` is a composition `C C'` of the
underlying cobordisms (`HomologyCobordism.IsComposition`, the bottom of `C` pasted to the top of
`C'`).
See more: habiro-unified-wrt, §16.4, unnumbered, prose.
Catalogue: qt-def-monoid-of-homology-cylinders-over-g-1. -/
def HomologyCobordism.Cylinder.IsStacking (C C' D : HomologyCobordism.Cylinder F o) : Prop :=
  C.1.IsComposition C'.1 D.1

/-- The monoid `H(F)` (`H_{g,1}` for `F = Σ_{g,1}`) of classes of homology cylinders: the
submonoid `C₁(Σ)` of the classes of homologically trivial cobordisms in a monoid `C(Σ)`. This
follows habiro-unified-wrt, §16.4, p. 63.
See more: habiro-unified-wrt, §16.4, unnumbered, prose.
Catalogue: qt-def-monoid-of-homology-cylinders-over-g-1. -/
abbrev HomologyCylinderMonoid (M : HomologyCobordismMonoid F o) : Submonoid M.Elem :=
  M.homologicallyTrivial

end HomologyCylinders

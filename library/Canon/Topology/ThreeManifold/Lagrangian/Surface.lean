import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Canon.Topology.ThreeManifold.Lagrangian.IntersectionLaw
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary


open CategoryTheory Geometry Geometry.SimplicialComplex AlgebraicTopology Set Topology

noncomputable section

abbrev stdPLCircle : Type := (stdSimplexBoundary 2).space

def IsForwardOnSegment {V : Type*} [AddCommGroup V] [Module ℝ V] (p q x y : V) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ x = AffineMap.lineMap p q a ∧ y = AffineMap.lineMap p q b

def stdPLCircle.IsForward (x y : stdPLCircle) : Prop :=
  ∃ j : Fin (2 + 1), IsForwardOnSegment (Finsupp.single j (1 : ℝ)) (Finsupp.single (j + 1) 1)
    (x : Fin (2 + 1) →₀ ℝ) y

abbrev stdPLTriangle : Type := _root_.stdSimplex ℝ (Fin (2 + 1))

def IsotopicThroughEmbeddings {X : Type} [TopologicalSpace X] (c c' : C(stdPLTriangle, X)) :
    Prop :=
  ∃ F : C(unitInterval × stdPLTriangle, X), (∀ t, IsEmbedding fun p => F (t, p)) ∧
    (∀ p, F (0, p) = c p) ∧ ∀ p, F (1, p) = c' p

def LinearMap.BilinForm.wallIndex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (A B C : Submodule ℝ V) : ℤ :=
  let P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
  let β : LinearMap.BilinForm ℝ P := ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
    (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype)
  (sigPos (LinearMap.BilinMap.toQuadraticMap β) : ℤ) - sigNeg (LinearMap.BilinMap.toQuadraticMap β)

open scoped Classical in
structure ExtendedSurface where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  pl : PLManifold 2 carrier
  orientation : pl.complex.Orientation 2
  boundaryIndex : Type
  param : boundaryIndex → stdPLCircle → carrier
  param_injective : ∀ i, Function.Injective (param i)
  param_isPLMap : ∀ i, (stdSimplexBoundary 2).IsPLMap fun x =>
    (pl.homeo.symm (param i x) : EuclideanSpace ℝ (Fin pl.N))
  param_disjoint : Pairwise fun i j => Disjoint (range (param i)) (range (param j))
  iUnion_range_param : ⋃ i, range (param i) =
    pl.homeo '' {x | (x : EuclideanSpace ℝ (Fin pl.N)) ∈ (pl.complex.boundary 2).space}
  param_orientation : ∀ i, ∃ S : Finset (stdPLCircle × stdPLCircle),
    (∀ z : stdPLCircle, ∃ xy ∈ S,
      (z : Fin (2 + 1) →₀ ℝ) ∈ segment ℝ (xy.1 : Fin (2 + 1) →₀ ℝ) xy.2) ∧
    ∀ xy ∈ S, stdPLCircle.IsForward xy.1 xy.2 ∧ ∃ a p q, orientation.toFun ![a, p, q] = 1 ∧
      ({p, q} : Finset _) ∈ (pl.complex.boundary 2).faces ∧
      IsForwardOnSegment p q (pl.homeo.symm (param i xy.1) : EuclideanSpace ℝ (Fin pl.N))
        (pl.homeo.symm (param i xy.2))
  form : LinearMap.BilinForm ℝ (realH1 carrier)
  form_isAlt : form.IsAlt
  form_isPLIntersectionForm : PLIntersection.IsPLIntersectionForm pl orientation form
  lagrangian : Submodule ℝ (realH1 carrier)
  maximal_isotropic : Maximal (fun V : Submodule ℝ (realH1 carrier) =>
    ∀ x ∈ V, ∀ y ∈ V, form x y = 0) lagrangian

attribute [instance] ExtendedSurface.topologicalSpace

namespace ExtendedSurface

variable {Y₁ Y₂ Y₃ : ExtendedSurface}

def IsPositiveChart (Y : ExtendedSurface) (c : C(stdPLTriangle, Y.carrier)) : Prop :=
  ∃ v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N), Y.orientation.toFun v = 1 ∧
    ∀ p : stdPLTriangle, (Y.pl.homeo.symm (c p) : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ∑ i, (p : Fin (2 + 1) → ℝ) i • v i

def IsPositiveSubchart (Y : ExtendedSurface) (c : C(stdPLTriangle, Y.carrier)) : Prop :=
  ∃ c₀, Y.IsPositiveChart c₀ ∧ ∃ (p : stdPLTriangle) (s : ℝ), 0 < s ∧ s ≤ 1 ∧
    ∀ x y : stdPLTriangle,
      (y : Fin (2 + 1) → ℝ) = (1 - s) • (p : Fin (2 + 1) → ℝ) + s • (x : Fin (2 + 1) → ℝ) →
        c x = c₀ y

def IsOrientationPreserving (Y₁ Y₂ : ExtendedSurface) (f : C(Y₁.carrier, Y₂.carrier)) : Prop :=
  ∀ a, Y₁.IsPositiveChart a → ∃ b, Y₂.IsPositiveChart b ∧
    Relation.ReflTransGen IsotopicThroughEmbeddings (f.comp a) b

def Contains (Y₁ Y₂ : ExtendedSurface) : Prop :=
  ∃ i : C(Y₂.carrier, Y₁.carrier), IsEmbedding i ∧ Y₂.pl.IsPLMap Y₁.pl i ∧
    IsOrientationPreserving Y₂ Y₁ i ∧
    Y₂.lagrangian.map (realH1Map i) ≤ Y₁.lagrangian ∧
    ∀ j₂ j₁, (range (i ∘ Y₂.param j₂) ∩ range (Y₁.param j₁)).Nonempty →
      i ∘ Y₂.param j₂ = Y₁.param j₁

/-- The identification that glues an extended surface along its boundary by an involution `g`
without fixed points of a union `Z` of boundary circles, reflecting parameterisations: `x` is
identified with `y = g x` when `x` lies at `s` on a circle `C` and `y` at the mirror image of `s`
on the partner of `C`.  The reflection exchanges the vertices `1` and `2` of the standard circle.

Such a `Z`, a closed submanifold of the boundary, consists of whole circles; `g` takes none to itself, as
the reflection has fixed points; so `g` is the same as a pairing of some of the circles.

Convention: the pairing is read off a permutation `τ` of the circles as its exchanged pairs: a circle takes part when `τ` moves it and `τ ∘ τ` brings it back; so an involution glues every circle it moves, and circles on longer cycles stay free.

See more: standard textbooks -/
def GluingRel (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (x y : Y.carrier) : Prop :=
  ∃ i, (τ i ≠ i ∧ τ (τ i) = i) ∧ ∃ s t : stdPLCircle,
    (t : Fin (2 + 1) →₀ ℝ) = Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ) ∧
    x = Y.param i s ∧ y = Y.param (τ i) t

/-- The glued surface `Y_g` as a space: each point of `Z` is identified with its image under `g`,
for the involution `g` of `ExtendedSurface.GluingRel`.

See more: standard textbooks -/
abbrev GluedSpace (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) : Type :=
  Quot (Y.GluingRel τ)

/-- The quotient map `q : Y → Y_g`.

See more: standard textbooks -/
def gluingMap (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) :
    C(Y.carrier, Y.GluedSpace τ) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

/-- The subspace `L_g = q_* L` of the first homology of `Y_g`.

See more: standard textbooks -/
def gluingLagrangian (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) :
    Submodule ℝ (realH1 (Y.GluedSpace τ)) :=
  Y.lagrangian.map (realH1Map (Y.gluingMap τ))

def IsGluing (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : ExtendedSurface) : Prop :=
  Function.Involutive τ ∧ ∃ e : Z.carrier ≃ₜ Y.GluedSpace τ,
    Z.lagrangian.map (realH1MapHomeomorph e) = Y.gluingLagrangian τ ∧
    (∀ x y, Z.form (realH1MapHomeomorph e.symm (realH1Map (Y.gluingMap τ) x))
      (realH1MapHomeomorph e.symm (realH1Map (Y.gluingMap τ) y)) = Y.form x y) ∧
    (∀ c, Y.IsPositiveSubchart c → Function.Injective (fun x => e.symm (Y.gluingMap τ (c x))) →
      ∃ c', Z.IsPositiveChart c' ∧ Relation.ReflTransGen IsotopicThroughEmbeddings
        (((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp (Y.gluingMap τ)).comp c) c') ∧
    ∀ j, ∃ i, τ i = i ∧ ∀ t, e (Z.param j t) = Y.gluingMap τ (Y.param i t)

def disjointUnionLagrangian (Y₁ Y₂ : ExtendedSurface) :
    Submodule ℝ (realH1 (Y₁.carrier ⊕ Y₂.carrier)) :=
  Y₁.lagrangian.map (realH1Map ⟨Sum.inl, continuous_inl⟩) ⊔
    Y₂.lagrangian.map (realH1Map ⟨Sum.inr, continuous_inr⟩)

structure Homeo (Y₁ Y₂ : ExtendedSurface) where
  toHomeomorph : Y₁.carrier ≃ₜ Y₂.carrier
  map_param : ∀ i, ∃ j, ∀ t, toHomeomorph (Y₁.param i t) = Y₂.param j t
  isOrientationPreserving : IsOrientationPreserving Y₁ Y₂ ⟨toHomeomorph, toHomeomorph.continuous⟩
  map_form : ∀ x y, Y₂.form (realH1MapHomeomorph toHomeomorph x)
    (realH1MapHomeomorph toHomeomorph y) = Y₁.form x y

def Homeo.refl (Y : ExtendedSurface) : Homeo Y Y where
  toHomeomorph := Homeomorph.refl _
  map_param i := ⟨i, fun _ => rfl⟩
  isOrientationPreserving := by
    unfold IsOrientationPreserving
    exact fun c hc => ⟨c, hc, .refl⟩
  map_form x y := by rw [realH1MapHomeomorph_refl]; rfl

def Homeo.trans (f : Homeo Y₁ Y₂) (g : Homeo Y₂ Y₃) : Homeo Y₁ Y₃ where
  toHomeomorph := f.toHomeomorph.trans g.toHomeomorph
  map_param i := by
    obtain ⟨j, hj⟩ := f.map_param i
    obtain ⟨k, hk⟩ := g.map_param j
    exact ⟨k, fun t => by rw [Homeomorph.trans_apply, hj, hk]⟩
  isOrientationPreserving := by
    have hf := f.isOrientationPreserving
    have hg := g.isOrientationPreserving
    unfold IsOrientationPreserving at hf hg ⊢
    intro c hc
    obtain ⟨c₁, hc₁, h₁⟩ := hf c hc
    obtain ⟨c₂, hc₂, h₂⟩ := hg c₁ hc₁
    let G : C(Y₂.carrier, Y₃.carrier) := ⟨g.toHomeomorph, g.toHomeomorph.continuous⟩
    refine ⟨c₂, hc₂, Relation.ReflTransGen.trans ?_ h₂⟩
    exact Relation.ReflTransGen.lift G.comp (fun a b ⟨H, hH, h0, h1⟩ => ⟨G.comp H,
      fun t => g.toHomeomorph.isEmbedding.comp (hH t), fun x => congrArg G (h0 x),
      fun x => congrArg G (h1 x)⟩) _ _ h₁
  map_form x y := by
    rw [realH1MapHomeomorph_trans]
    exact (g.map_form _ _).trans (f.map_form x y)

def Isotopic (f g : Homeo Y₁ Y₂) : Prop :=
  ∃ H : ContinuousMap.Homotopy (⟨f.toHomeomorph, f.toHomeomorph.continuous⟩ : C(_, _))
      ⟨g.toHomeomorph, g.toHomeomorph.continuous⟩,
    ∀ t, ∃ k : Homeo Y₁ Y₂, ∀ x, H (t, x) = k.toHomeomorph x

abbrev MappingClass (Y₁ Y₂ : ExtendedSurface) : Type := Quot (Isotopic (Y₁ := Y₁) (Y₂ := Y₂))

def MappingClass.homologyMap (c : MappingClass Y₁ Y₂) : realH1 Y₁.carrier →ₗ[ℝ] realH1 Y₂.carrier :=
  Quot.lift (fun f : Homeo Y₁ Y₂ => realH1MapHomeomorph f.toHomeomorph)
    (fun h k ⟨K, _⟩ => congrArg ModuleCat.Hom.hom <|
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom ⟨h.toHomeomorph, h.toHomeomorph.continuous⟩)
        (g := TopCat.ofHom ⟨k.toHomeomorph, k.toHomeomorph.continuous⟩)
        (C := ModuleCat.{0} ℝ) K (ModuleCat.of ℝ ℝ) 1) c

def MappingClass.trans (c₁ : MappingClass Y₁ Y₂) (c₂ : MappingClass Y₂ Y₃) : MappingClass Y₁ Y₃ :=
  Quot.mk _ ((Quot.out c₁).trans (Quot.out c₂))

structure ExtendedMorphism (Y₁ Y₂ : ExtendedSurface) where
  mappingClass : MappingClass Y₁ Y₂
  framing : ℤ

def ExtendedMorphism.id (Y : ExtendedSurface) : ExtendedMorphism Y Y :=
  ⟨Quot.mk _ (Homeo.refl Y), 0⟩

def ExtendedMorphism.comp (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂) :
    ExtendedMorphism Y₁ Y₃ where
  mappingClass := f.mappingClass.trans g.mappingClass
  framing := g.framing + f.framing + Y₃.form.wallIndex
    (Y₁.lagrangian.map (f.mappingClass.trans g.mappingClass).homologyMap)
    (Y₂.lagrangian.map g.mappingClass.homologyMap) Y₃.lagrangian

structure FramedHomeo (Y₁ Y₂ : ExtendedSurface) where
  homeo : Homeo Y₁ Y₂
  framing : ℤ

def FramedHomeo.toExtendedMorphism (f : FramedHomeo Y₁ Y₂) : ExtendedMorphism Y₁ Y₂ :=
  ⟨Quot.mk _ f.homeo, f.framing⟩

abbrev MappingClassGroup (Y : ExtendedSurface) : Type := ExtendedMorphism Y Y

instance (Y : ExtendedSurface) : One (MappingClassGroup Y) := ⟨ExtendedMorphism.id Y⟩

instance (Y : ExtendedSurface) : Mul (MappingClassGroup Y) := ⟨ExtendedMorphism.comp⟩

def shaleWeilCocycle (Y : ExtendedSurface) (f g : MappingClass Y Y) : ℤ :=
  Y.form.wallIndex (Y.lagrangian.map (g.trans f).homologyMap) (Y.lagrangian.map f.homologyMap)
    Y.lagrangian

end ExtendedSurface

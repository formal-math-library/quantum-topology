/-
Tests for the quantum representation in operator form.
-/
import Canon.QuantumRep.Basic
import Canon.Lemmas.Checks.QuantumRepProjective
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.QuantumRep.TwistPower
import Canon.Lemmas.QuantumRep.TorusRank
import Canon.Lemmas.QuantumRep.TorusModularKernel
import Canon.Lemmas.QuantumRep.OtherDimension
import Canon.Lemmas.QuantumRep.LevelTwo
import Canon.Lemmas.QuantumRep.BoundaryTwist
import Canon.Lemmas.QuantumRep.TorusTwelfthRoot
import Canon.Lemmas.QuantumRep.TorusMatrixModel
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.FurtherNotions.CylinderAction.Conjugation
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for `QuantumRep.rep`

For a mapping class that preserves the colours there is exactly one automorphism of the operator
space that moves the classes of framed links as the representatives of the class move the links,
and it is the quantum representation of the class.
The quantum representation of such a class is computed on the class of
every framed link, for every representative of the class, and it is the only automorphism of the
operator space with these values; a single representative determines it.  The trivial class goes to
the identity, products to products and inverses to inverses, so that without marked points the
representation is a homomorphism with a normal kernel; there it also sends a stack of links to the
stack of the images, so it is an automorphism of the algebra of operators.  With finitely many
marked points a class is in the domain as soon as one representative preserves the colours.  The
class of the empty link, the identity operator, is fixed by every mapping class.  A mapping class
goes to the identity exactly when it fixes the class of every framed link, and, whenever the
operator space is identified with the endomorphisms of a vector space on which the class is
implemented by conjugation, exactly when the implementing operator is a scalar.  At the level `2`,
where the vector spaces of the theory are lines, every mapping class goes to the identity.  On the
torus the representation restricts to a representation of the modular group, and the elliptic
involution goes to the identity at every parameter.  On a manifold of another dimension the operator
space is zero and every mapping class goes to the identity.

At the twelfth roots of unity the representation of the torus is computed on the Dehn twist
`(z, w) ↦ (z * w, w)`.  There the skein module of `ℝ³` has a linear functional which reads off
the number of components and the total self-linking number modulo `4` of a framed link, and the
`k`-th power of the twist adds `k` to the total self-linking number of the band over the curve of
slope `(0, 1)`, seen in `ℝ³`.  So at a primitive twelfth root of unity, the parameter of the
first level `r = 3`, the `k`-th power of the image of the twist is not the identity unless `4`
divides `k`, and its order is exactly `4`; the twist is not central, and the operator space is
not spanned by the identity operator.  The twist sends the class of the band of slope `(0, 1)`
to the class of the band of slope `(1, 1)`, another element of the operator space, and the
quarter turn `(z, w) ↦ (w⁻¹, z)`, which exchanges the bands of slopes `(1, 0)` and `(0, 1)`, is
not sent to the identity either: the classes of these bands are linearly independent.  A matrix
of the modular group is sent to the identity exactly when it is congruent to `1` or `-1`
modulo `4`.

On the annulus with marked points on its middle circle a spin by whole turns, a product of
twists along the boundary, goes to the identity, and the spin by one `n`-th of a turn, a class of
infinite order, has an image of order dividing `n`; the spin moves a marked point to the next
one, and its class is in the domain only when the colours allow it.

The quantum representation agrees with the projective action of the theory on its vector space.
Let `V` be the space of a closed surface, in the form which a Heegaard splitting of the 3-sphere
along the surface gives it.  Sending the class of a framed link to its operator on `V` is a linear
map to the endomorphisms of `V`, and it carries the quantum representation of a mapping class to
the conjugation by every automorphism of `V` that represents the value of
`WRT.IsQuantumRepresentation` at this class.  When the mapping class extends over the handlebody,
such an automorphism is the one that moves the links in the handlebody.  On the torus, at the
level `r = 3`, the operator space is the whole space of endomorphisms of `V`.  In every field theory
with framed links the mapping classes act on the state spaces by their mapping cylinders; where the
cylinders with framed links depend linearly on the classes of the links in the operator space, the
quantum representation is the conjugation by this action.
-/

namespace FurtherNotions

open scoped Manifold ContDiff
open QuantumRep Skein

section SpaceOfTheTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {g : ℕ}

/-- **Agreement with the action on the space of the theory.**  Let `s` be a Heegaard splitting of
the 3-sphere along the closed surface `S`, and `V` the vector space of `S`.  There is a linear map
`Φ` from the operator space to the endomorphisms of `V` which sends the class of every framed link
of `S × ℝ` to its operator on `V`.  Let `ρ` be the quantum representation of the theory, a
homomorphism from the mapping class group to the automorphisms of `V` up to scalars, and let `T`
represent `ρ φ`.  Then `Φ` carries the action of `φ` on operators to the conjugation by `T`. -/
theorem exists_apply_rep_eq_conj [IsEmpty (I.boundary S)] (s : WRT.HeegaardSplitting o g)
    (A : ℂˣ) :
    ∃ Φ : OperatorSpace o ∅ A 0 0 →ₗ[ℂ] Module.End ℂ (WRT.BHMVSpace s ℂ A),
      (∀ K (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)), (L : Set (S × ℝ)) = shadow K →
        Φ (OperatorSpace.mk o ∅ A 0 0 K) = WRT.skeinOperator s ℂ A (SkeinModule.mk _ ℂ A L)) ∧
      ∀ p ρ, WRT.IsQuantumRepresentation s p A ρ → ∀ φ T, QuotientGroup.mk T = ρ φ →
        ∀ x, Φ (rep o ∅ A 0 0 φ (preservesColours_empty 0 φ) x) =
          T.toLinearMap ∘ₗ Φ x ∘ₗ T.symm.toLinearMap := by
  obtain ⟨Φ, hΦ⟩ := s.exists_linearMap_operatorSpace A 0 0
  refine ⟨Φ, hΦ, fun p ρ hρ φ T hT x => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact apply_rep_eq_conj s hΦ ((hρ.2.2 ρ).2 rfl f T hT) _ x

/-- The map `φ` extends the diffeomorphism `f` of the surface over the first handlebody of the
splitting: it is a smooth injective map of the handlebody to itself, preserves the orientation and
is `f × id` on the collar of the surface. -/
def ExtendsOverHandlebody (s : WRT.HeegaardSplitting o g) (f : Surface.diffeoGroup o (∅ : Set S))
    (φ : s.lower → s.lower) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
    s.lowerOrientation.Preserves s.lowerOrientation φ ∧
    ∀ q : S × ℝ, φ (s.collar q) = s.collar ((f : S ≃ₜ S) q.1, q.2)

/-- **A diffeomorphism that extends over the handlebody.**  The space `V` is spanned by the framed
links of the first handlebody of the splitting.  Let the diffeomorphism `f` of the surface extend
over this handlebody as `φ`, and let the automorphism `T` of `V` send every framed link `L₁` to
`φ(L₁)`.  Then `Φ` carries the quantum representation of the class of `f` to the conjugation by
`T`. -/
theorem apply_rep_eq_conj_of_extension (s : WRT.HeegaardSplitting o g) {A : ℂˣ}
    {Φ : OperatorSpace o ∅ A 0 0 →ₗ[ℂ] Module.End ℂ (WRT.BHMVSpace s ℂ A)}
    (hΦ : ∀ K (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)), (L : Set (S × ℝ)) = shadow K →
      Φ (OperatorSpace.mk o ∅ A 0 0 K) = WRT.skeinOperator s ℂ A (SkeinModule.mk _ ℂ A L))
    (f : Surface.diffeoGroup o (∅ : Set S)) (φ : s.lower → s.lower)
    (hφ : ExtendsOverHandlebody s f φ) (T : WRT.BHMVSpace s ℂ A ≃ₗ[ℂ] WRT.BHMVSpace s ℂ A)
    (hT : ∀ L₁, T (WRT.BHMVSpace.ofLink s ℂ A L₁) = WRT.BHMVSpace.ofLink s ℂ A (L₁.map φ))
    (x : OperatorSpace o ∅ A 0 0) :
    Φ (rep o ∅ A 0 0 (QuotientGroup.mk f) (preservesColours_empty 0 _) x) =
      T.toLinearMap ∘ₗ Φ x ∘ₗ T.symm.toLinearMap :=
  apply_rep_eq_conj s hΦ
    (comp_skeinOperator_of_extension s hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2 hT) _ x

/-- **The projective action is determined.**  Let the operators of a closed surface be the
endomorphisms of a vector space `V`, stacks of links going to composites.  The mapping class group
acts on `V` up to scalars in exactly one way for which the quantum representation of every class
`φ` is the conjugation by every automorphism `T` of `V` that represents the action of `φ`. -/
theorem existsUnique_projectiveAction [IsEmpty (I.boundary S)] {A : ℂˣ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (e : OperatorSpace o ∅ A 0 0 ≃ₗ[ℂ] Module.End ℂ V)
    (he : ∀ L₁ L₂, e (OperatorSpace.mk o ∅ A 0 0 (L₁.stack L₂)) =
      e (OperatorSpace.mk o ∅ A 0 0 L₁) * e (OperatorSpace.mk o ∅ A 0 0 L₂)) :
    ∃! ρ : Surface.Mod o (∅ : Set S) →* (V ≃ₗ[ℂ] V) ⧸ Subgroup.center (V ≃ₗ[ℂ] V),
      ∀ φ (T : V ≃ₗ[ℂ] V), ρ φ = QuotientGroup.mk T → ∀ x,
        e (rep o ∅ A 0 0 φ (preservesColours_empty 0 φ) x) =
          T.toLinearMap ∘ₗ e x ∘ₗ T.symm.toLinearMap :=
  Checks.QuantumRepProjective.existsUnique_projectiveAction e he

end SpaceOfTheTheory

section MappingCylinders

open BordismB BordismB.ClosedOrientedManifold

variable {V : ExtendedSurface → Type*} [∀ Y, AddCommGroup (V Y)] [∀ Y, Module ℂ (V Y)]

/-- The operator space of an extended surface without marked points. -/
abbrev Operators (Y : ExtendedSurface) (A : ℂˣ) : Type :=
  OperatorSpace Y.surface.orientation (∅ : Set Y.surface.carrier) A 0 0

/-- The map `Φ` sends the class of every framed link `K` of `Y × ℝ` to the linear map which the
theory `Z` gives to the cylinder `Y × [0, 1]` with the framed link `L`.  Here `L` is `K` with its
heights read through the sigmoid function, which maps `ℝ` onto the open interval `(0, 1)`. -/
def SendsLinksToCylinders (Z : ExtendedLinkTQFT V) {Y : ExtendedSurface} {A : ℂˣ}
    (Φ : Operators Y A →ₗ[ℂ] Module.End ℂ (V Y)) : Prop :=
  ∀ K (L : FramedLink (𝓡∂ (2 + 1)) (cylinder Y.surface).carrier),
    (fun w => ((cylinderDiffeomorph Y.surface w).2, ((cylinderDiffeomorph Y.surface w).1 : ℝ))) ''
      (L : Set (cylinder Y.surface).carrier) = Prod.map id Real.sigmoid '' shadow K →
    Φ (OperatorSpace.mk Y.surface.orientation ∅ A 0 0 K) =
      Z.linkMap (ExtendedBordismB.cylinder Y.surface Y.isLagrangian Y.isLagrangian) L

/-- **Agreement with the action of a field theory by mapping cylinders.**  Let `Z` be a quantum
field theory with framed links and `Y` an extended surface.  The extended mapping class group of `Y`
acts on the state space `V Y`: the class of `f` with the weight `n` acts by the mapping cylinder of
`f` of weight `n`.  Let `Φ` be a linear map of the operator space which sends the class of every
framed link to the map of the cylinder `Y × [0, 1]` with this link.  Then `Φ` carries the quantum
representation of the class of `f` to the conjugation by this action, for every weight. -/
theorem exists_action_apply_rep_eq_conj (Z : ExtendedLinkTQFT V) (Y : ExtendedSurface) :
    ∃ ρ : Y.extendedMappingClassGroup →* (V Y ≃ₗ[ℂ] V Y),
      (∀ (f : OrientedDiffeo Y.surface Y.surface) (n : ℤ), (ρ (IsotopyClass.mk f, n)).toLinearMap =
        Z.map ⟨(ExtendedBordismB.mappingCylinder f.1 f.2).toBordismB, n⟩) ∧
      ∀ (A : ℂˣ) (Φ : Operators Y A →ₗ[ℂ] Module.End ℂ (V Y)), SendsLinksToCylinders Z Φ →
        ∀ (f : OrientedDiffeo Y.surface Y.surface) (φ : Surface.diffeoGroup
          Y.surface.orientation ∅), (∀ y, φ.1 y = f.1 y) → ∀ (n : ℤ) (x : Operators Y A),
            Φ (rep Y.surface.orientation ∅ A 0 0 (QuotientGroup.mk φ) (by simp) x) =
              (ρ (IsotopyClass.mk f, n)).toLinearMap ∘ₗ Φ x ∘ₗ
                (ρ (IsotopyClass.mk f, n)).symm.toLinearMap :=
  CylinderAction.exists_monoidHom_apply_rep_eq_conj Z Y

end MappingCylinders

/-- **The torus at the level `r = 3`.**  There is a Heegaard splitting of the 3-sphere along the
torus such that at every primitive twelfth root of unity `A` the theory has a quantum
representation `ρ` on the space `V` of the torus, and the operator space is the whole space of
endomorphisms of `V`: the classes of framed links go to their operators.  The quantum
representation of a mapping class `φ` is then the conjugation by every automorphism of `V` that
represents `ρ φ`, and by no other automorphism. -/
theorem exists_linearEquiv_end_rep_torus :
    ∃ s : WRT.HeegaardSplitting Surface.torusOrientation 1, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * 3) →
      ∃ (Φ : OperatorSpace Surface.torusOrientation ∅ A 0 0 ≃ₗ[ℂ]
          Module.End ℂ (WRT.BHMVSpace s ℂ A)) (ρ : _),
        WRT.IsQuantumRepresentation s (2 * 3) A ρ ∧
        (∀ K (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)),
          (L : Set ((Circle × Circle) × ℝ)) = shadow K →
            Φ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 K) =
              WRT.skeinOperator s ℂ A (SkeinModule.mk _ ℂ A L)) ∧
        ∀ φ T, QuotientGroup.mk T = ρ φ ↔
          ∀ x, Φ (rep Surface.torusOrientation ∅ A 0 0 φ (preservesColours_empty 0 φ) x) =
            T.toLinearMap ∘ₗ Φ x ∘ₗ T.symm.toLinearMap := by
  obtain ⟨s, hl, hb⟩ := WRT.Clifford.exists_splitting
  refine ⟨s, fun A hA => ?_⟩
  obtain ⟨hspan, hinj⟩ := span_eq_top_and_mem_radical_torus s hl hb hA
  obtain ⟨Φ, ρ, hΦ, h, hρ⟩ := exists_linearEquiv_end (c := 0) (d := 0) s hinj hspan
  exact ⟨Φ, ρ, hρ _ (by norm_num) hA, hΦ, h⟩

end FurtherNotions

namespace QuantumRep

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)

/-- Existence and uniqueness.  Let `φ` be a mapping class all of whose representatives preserve
the colours.  An automorphism `T` of the operator space moves the classes of framed links as the
representatives of `φ` move the links exactly when `T` is the quantum representation of `φ`.
From right to left this is existence: the quantum representation moves the links.  From left to
right it is uniqueness.  So there is exactly one such automorphism. -/
theorem forall_apply_mk_iff_eq_rep [T2Space S] (φ : Surface.Mod o P)
    (hφ : ∀ g : Surface.diffeoGroup o P, (QuotientGroup.mk g : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p)
    (T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d) :
    (∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
        shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
          T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L') ↔
      T = rep o P A c d φ hφ :=
  ⟨fun hT => (rep_eq_of_isInducedBy hφ hT).symm, fun hT => hT ▸ rep_isInducedBy hφ⟩

/-- Value on link classes.  Let `φ` be a mapping class all of whose representatives preserve the
colours, and `f` one of its representatives.  The quantum representation of `φ` sends the class
of a framed link `L` to the class of any framed link lying over the image of `L` under
`f × id`. -/
theorem rep_apply_mk [T2Space S] (φ : Surface.Mod o P)
    (hφ : ∀ g : Surface.diffeoGroup o P, (QuotientGroup.mk g : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p)
    (f : Surface.diffeoGroup o P) (hf : (QuotientGroup.mk f : Surface.Mod o P) = φ)
    (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ))
    (h : shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L) :
    rep o P A c d φ hφ (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L' :=
  rep_mk_of_shadow hφ f hf h

/-- The image of a framed link under `f × id` is a framed link, so the previous test gives the
value of the quantum representation on every link class. -/
theorem exists_rep_apply_mk [T2Space S] (φ : Surface.Mod o P)
    (hφ : ∀ g : Surface.diffeoGroup o P, (QuotientGroup.mk g : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p)
    (f : Surface.diffeoGroup o P) (hf : (QuotientGroup.mk f : Surface.Mod o P) = φ)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    ∃ L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L ∧
      rep o P A c d φ hφ (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L' := by
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
  exact ⟨L', hL', rep_mk_of_shadow hφ f hf hL'⟩

/-- Uniqueness.  An automorphism of the operator space that moves the classes of framed links as
one representative `f` moves the links is the quantum representation of the class of `f`.  So the
value does not depend on the representative, and nothing is left to a choice. -/
theorem eq_rep_of_forall_apply_mk [T2Space S] (φ : Surface.Mod o P)
    (hφ : ∀ g : Surface.diffeoGroup o P, (QuotientGroup.mk g : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p)
    (f : Surface.diffeoGroup o P) (hf : (QuotientGroup.mk f : Surface.Mod o P) = φ)
    (T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d)
    (hT : ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
        T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L') :
    T = rep o P A c d φ hφ := by
  refine linearEquiv_operatorSpace_ext fun L => ?_
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
  rw [hT L L' hL', rep_mk_of_shadow hφ f hf hL']

/-- The domain, for finitely many marked points.  When the marked points are finite in number,
a diffeomorphism of the marked surface that preserves their colours has a mapping class in the
domain of the quantum representation: every other representative of the class moves the marked
points in the same way.  The class acts on link classes through this diffeomorphism. -/
theorem exists_rep_apply_mk_of_finite [T2Space S] [T1Space S] (hP : P.Finite)
    (f : Surface.diffeoGroup o P)
    (hf : ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p)
    (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ))
    (h : shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L) :
    ∃ hφ : ∀ g : Surface.diffeoGroup o P,
        (QuotientGroup.mk g : Surface.Mod o P) = QuotientGroup.mk f →
          ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p,
      rep o P A c d (QuotientGroup.mk f) hφ (OperatorSpace.mk o P A c d L) =
        OperatorSpace.mk o P A c d L' :=
  ⟨preservesColours_mk_of_isTotallyDisconnected hP.isTotallyDisconnected f hf,
    rep_mk_of_shadow _ f rfl h⟩

/-- Value: the trivial mapping class goes to the identity. -/
theorem rep_map_one [T2Space S]
    (h1 : ∀ g : Surface.diffeoGroup o P, (QuotientGroup.mk g : Surface.Mod o P) = 1 →
      ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p) :
    rep o P A c d 1 h1 = 1 :=
  rep_one h1

/-- A diffeomorphism that is smoothly isotopic to the identity through diffeomorphisms of the
marked surface acts as the identity on the operator space. -/
theorem rep_mk_eq_one_of_mem_smoothIsotopicToOne [T2Space S] (f : Surface.diffeoGroup o P)
    (hf : f ∈ Surface.smoothIsotopicToOne o P)
    (hd : ∀ g : Surface.diffeoGroup o P,
      (QuotientGroup.mk g : Surface.Mod o P) = QuotientGroup.mk f →
        ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p) :
    rep o P A c d (QuotientGroup.mk f) hd = 1 := by
  have h1 : (QuotientGroup.mk f : Surface.Mod o P) = 1 := (QuotientGroup.eq_one_iff f).2 hf
  refine rep_eq_of_isInducedBy hd ?_
  rw [h1]
  exact isInducedBy_one (h1 ▸ hd)

/-- The quantum representation is multiplicative on the classes preserving the colours. -/
theorem rep_map_mul [T2Space S] (φ ψ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p)
    (hψ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = ψ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p)
    (hφψ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ * ψ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    rep o P A c d (φ * ψ) hφψ = rep o P A c d φ hφ * rep o P A c d ψ hψ :=
  rep_mul hφ hψ

/-- The quantum representation of the inverse of a class preserving the colours is the inverse
automorphism. -/
theorem rep_map_inv [T2Space S] (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p)
    (hinv : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ⁻¹ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    rep o P A c d φ⁻¹ hinv = (rep o P A c d φ hφ)⁻¹ :=
  rep_inv hφ

/-- Value: every mapping class in the domain fixes the class of the empty link, which is the
identity operator. -/
theorem rep_apply_mk_empty [T2Space S] (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    rep o P A c d φ hφ (OperatorSpace.mk o P A c d ∅) = OperatorSpace.mk o P A c d ∅ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine rep_mk_of_shadow hφ f rfl ?_
  simp [shadow, Skein.FramedLink.coe_empty]

/-- Without marked points the quantum representation is multiplicative on all mapping classes. -/
theorem rep_map_mul_of_no_marked_point [T2Space S] (φ ψ : Surface.Mod o (∅ : Set S)) :
    rep o ∅ A c d (φ * ψ) = rep o ∅ A c d φ * rep o ∅ A c d ψ :=
  rep_mul (preservesColours_empty d φ) (preservesColours_empty d ψ)

/-- Without marked points the quantum representation of a power is the power: the order of the
image of a mapping class divides the order of the class. -/
theorem rep_map_pow_of_no_marked_point [T2Space S] (φ : Surface.Mod o (∅ : Set S)) (n : ℕ) :
    rep o ∅ A c d (φ ^ n) = rep o ∅ A c d φ ^ n :=
  map_pow (repHom o ∅ A c d (preservesColours_empty d)) φ n

/-- Without marked points, conjugate mapping classes go to the identity together: the classes
sent to the identity form a normal subgroup. -/
theorem rep_conj_eq_one_iff_of_no_marked_point [T2Space S] (φ ψ : Surface.Mod o (∅ : Set S)) :
    rep o ∅ A c d (ψ * φ * ψ⁻¹) = 1 ↔ rep o ∅ A c d φ = 1 :=
  rep_conj_eq_one_iff φ ψ

/-- The quantum representation respects the composition of operators.  On a surface without
boundary and without marked points, operators are composed by stacking links, and the class of a
diffeomorphism `f` sends the class of `L₁` stacked above `L₂` to the class of the stack of their
images under `f × id`: the quantum representation is an automorphism of the algebra of
operators, as the conjugation by an invertible operator is. -/
theorem rep_apply_mk_stack [T2Space S] [IsEmpty (I.boundary S)]
    (f : Surface.diffeoGroup o (∅ : Set S))
    (L₁ L₂ L₁' L₂' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
    (h₁ : shadow L₁' = Prod.map (f : S ≃ₜ S) id '' shadow L₁)
    (h₂ : shadow L₂' = Prod.map (f : S ≃ₜ S) id '' shadow L₂) :
    (rep o ∅ A c d (QuotientGroup.mk f)) (OperatorSpace.mk o ∅ A c d (L₁.stack L₂)) =
      OperatorSpace.mk o ∅ A c d (L₁'.stack L₂') :=
  rep_mk_stack o A c d f h₁ h₂

/-- Acting trivially on curve operators.  A mapping class preserving the colours goes to the
identity exactly when it fixes the class of every framed link: for a representative `f`, the
class of a framed link `L` equals the class of every framed link lying over the image of `L`
under `f × id`. -/
theorem rep_eq_one_iff [T2Space S] (φ : Surface.Mod o P)
    (hφ : ∀ g : Surface.diffeoGroup o P, (QuotientGroup.mk g : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p)
    (f : Surface.diffeoGroup o P) (hf : (QuotientGroup.mk f : Surface.Mod o P) = φ) :
    rep o P A c d φ hφ = 1 ↔
      ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
        shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
        OperatorSpace.mk o P A c d L' = OperatorSpace.mk o P A c d L := by
  constructor
  · intro h L L' hL
    have h2 := rep_mk_of_shadow (A := A) (c := c) hφ f hf hL
    rw [h] at h2
    exact h2.symm
  · intro h
    refine linearEquiv_operatorSpace_ext fun L => ?_
    obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
    rw [rep_mk_of_shadow (A := A) (c := c) hφ f hf hL', h L L' hL']
    rfl

/-- Acting by a scalar.  Suppose the operator space is identified, by a linear bijection `e`,
with the space of all endomorphisms of a complex vector space `V`, and that the automorphism `T`
of `V` implements the mapping class `φ`: the action of `φ` on operators corresponds to the
conjugation `x ↦ T ∘ x ∘ T⁻¹`.  Then `φ` goes to the identity of the operator space exactly when
`T` is a multiple of the identity of `V`. -/
theorem rep_eq_one_iff_exists_smul [T2Space S] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : OperatorSpace o P A c d ≃ₗ[ℂ] Module.End ℂ V) (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p)
    (T : V ≃ₗ[ℂ] V)
    (hT : ∀ x, e (rep o P A c d φ hφ x) = T.toLinearMap ∘ₗ e x ∘ₗ T.symm.toLinearMap) :
    rep o P A c d φ hφ = 1 ↔ ∃ a : ℂ, ∀ v, T v = a • v := by
  rw [← LinearEquiv.conjAlgAut_eq_one_iff]
  constructor
  · intro h
    ext y v
    have h2 := hT (e.symm y)
    rw [h, LinearEquiv.coe_one, id_eq, LinearEquiv.apply_symm_apply] at h2
    exact (congrArg (fun g : Module.End ℂ V => g v) h2).symm
  · intro h
    ext x
    apply e.injective
    rw [hT x, ← LinearEquiv.conjAlgAut_apply, h]
    rfl

/-- The level `2`.  For `A⁴ = -1` the vector spaces of the theory are lines, on which every
mapping class acts by a scalar: every mapping class in the domain goes to the identity of the
operator space. -/
theorem rep_eq_one_of_level_two [T2Space S] (hA : (A : ℂ) ^ 4 = -1) (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    rep o P A c d φ hφ = 1 :=
  LinearEquiv.toLinearMap_injective
    (OperatorSpace.eq_id_of_apply_mk_empty_of_pow_four o P c d hA _
      (rep_apply_mk_empty o P A c d φ hφ))

/-- Outside the surfaces: on a manifold whose dimension is not two (and whose marked points are
not dense) the operator space is zero, and every mapping class in the domain goes to the
identity. -/
theorem rep_eq_one_of_finrank_ne_two [T2Space S] [Nonempty (punctured P)]
    (h : Module.finrank ℝ E ≠ 2)
    (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    rep o P A c d φ hφ = 1 := by
  have := OperatorSpace.subsingleton_of_finrank_ne_two o P A c d h
  ext y
  exact Subsingleton.elim _ _

end General

section Torus

/-- Value on the torus: the trivial mapping class goes to the identity of the operator space, at
every parameter. -/
theorem rep_torus_one (A : ℂˣ)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    rep Surface.torusOrientation ∅ A c d 1 = 1 :=
  rep_one _

/-- On the torus every mapping class fixes the class of the empty link, and at the parameter
`A = -1` this class is not zero: the operator space is not the zero space there. -/
theorem rep_torus_apply_mk_empty
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (φ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) :
    (rep Surface.torusOrientation ∅ (-1) c d φ)
        (OperatorSpace.mk Surface.torusOrientation ∅ (-1) c d ∅) =
      OperatorSpace.mk Surface.torusOrientation ∅ (-1) c d ∅ ∧
    OperatorSpace.mk Surface.torusOrientation ∅ (-1) c d ∅ ≠ 0 :=
  ⟨rep_apply_mk_empty Surface.torusOrientation ∅ (-1) c d φ _,
    OperatorSpace.mk_empty_ne_zero_torus (Or.inr (by norm_num)) c d⟩

/-- The modular group acts on the operator space of the torus: for integer matrices `M`, `N` of
determinant one, realised by the diffeomorphisms `(x, y) ↦ (x ^ a * y ^ b, x ^ c * y ^ d)` of the
torus, the quantum representation of the class of the product is the product. -/
theorem rep_torus_mul (A : ℂˣ)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (fM fN fMN : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hM : ∀ x : Circle × Circle, (fM : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 ^ M 0 0 * x.2 ^ M 0 1, x.1 ^ M 1 0 * x.2 ^ M 1 1))
    (hN : ∀ x : Circle × Circle, (fN : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 ^ N 0 0 * x.2 ^ N 0 1, x.1 ^ N 1 0 * x.2 ^ N 1 1))
    (hMN : ∀ x : Circle × Circle, (fMN : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 ^ (M * N) 0 0 * x.2 ^ (M * N) 0 1, x.1 ^ (M * N) 1 0 * x.2 ^ (M * N) 1 1)) :
    rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk fMN) =
      rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk fM) *
        rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk fN) := by
  have e : ∀ (K : Matrix.SpecialLinearGroup (Fin 2) ℤ)
      (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))),
      (∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x =
        (x.1 ^ K 0 0 * x.2 ^ K 0 1, x.1 ^ K 1 0 * x.2 ^ K 1 1)) →
      f = Torus.slDiffeo Surface.torusOrientation K := fun K f hf =>
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_apply Surface.torusOrientation K x).symm)
  rw [e M fM hM, e N fN hN, e (M * N) fMN hMN, map_mul, QuotientGroup.mk_mul]
  exact rep_mul (preservesColours_empty d _) (preservesColours_empty d _)

/-- The Dehn twist of the torus is not sent to the identity at twelfth roots of unity.  Let
`A ^ 12 = 1` and `A ^ 3 ≠ -1`, and let `f` be the Dehn twist `(z, w) ↦ (z * w, w)` of the torus.
The twist carries the band over the curve of slope `(0, 1)`, of total self-linking number `0` in
`ℝ³`, to the band over the curve of slope `(1, 1)`, of total self-linking number `1`, and the
linking functional of `ℝ³` tells the two apart. -/
theorem rep_torus_twist_ne_one {A : ℂˣ} (hA : A ^ 12 = 1) (hA3 : (A : ℂ) ^ 3 ≠ -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f) ≠ 1 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation x).symm)
  rw [e]
  exact rep_torus_twist_ne_one_of_linkingValue hA hA3 c d (Skein.linkingFunctional ℂ A hA)
    (Skein.linkingFunctional_mk ℂ A hA)

/-- The order of the image of the Dehn twist.  Let `A ^ 12 = 1` and `A ^ 6 ≠ 1`, as for the
primitive twelfth roots of unity, and let `f` be the Dehn twist `(z, w) ↦ (z * w, w)` of the
torus.  The `k`-th power of the quantum representation of the class of `f` is not the identity
unless `4` divides `k`: the `k`-th power of the twist adds `k` to the total self-linking number
modulo `4` of the band over the curve of slope `(0, 1)`. -/
theorem rep_torus_twist_pow_ne_one {A : ℂˣ} (hA : A ^ 12 = 1) (hA6 : (A : ℂ) ^ 6 ≠ 1) {k : ℕ}
    (hk : ¬4 ∣ k)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f) ^ k ≠ 1 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation x).symm)
  rw [e, ← rep_map_pow_of_no_marked_point]
  exact rep_torus_twist_pow_ne_one_of_linkingValue hA hA6 hk c d (Skein.linkingFunctional ℂ A hA)
    (Skein.linkingFunctional_mk ℂ A hA)

/-- A primitive twelfth root of unity `A` satisfies `A ^ 6 ≠ 1` and `A ^ 3 ≠ -1`. -/
theorem pow_six_ne_one_and_pow_three_ne_neg_one {A : ℂˣ} (hA : IsPrimitiveRoot A 12) :
    (A : ℂ) ^ 6 ≠ 1 ∧ (A : ℂ) ^ 3 ≠ -1 := by
  have h6 : (A : ℂ) ^ 6 ≠ 1 := fun h => by
    have h' : A ^ 6 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
    have := hA.dvd_of_pow_eq_one 6 h'
    omega
  refine ⟨h6, fun h3 => h6 ?_⟩
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3]
  norm_num

/-- The first level.  At a primitive `4r`-th root of unity with `r = 3`, some mapping class of
the torus outside the centre of the mapping class group is not sent to the identity: the class
of the Dehn twist `(z, w) ↦ (z * w, w)`, which does not commute with the class of the quarter
turn `(z, w) ↦ (w⁻¹, z)`.  No power of its image below the fourth is the identity. -/
theorem exists_notMem_center_rep_ne_one {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * 3)) :
    ∃ h : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)),
      h ∉ Subgroup.center (Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ∧
      rep Surface.torusOrientation ∅ A 0 0 h ≠ 1 ∧
      rep Surface.torusOrientation ∅ A 0 0 h ^ 2 ≠ 1 ∧
      rep Surface.torusOrientation ∅ A 0 0 h ^ 3 ≠ 1 := by
  have h12 : A ^ 12 = 1 := hA.pow_eq_one
  obtain ⟨h6, h3⟩ := pow_six_ne_one_and_pow_three_ne_neg_one hA
  have hf := Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation
  refine ⟨Torus.modHom Surface.torusOrientation Torus.twistMatrix, fun hc => ?_,
    rep_torus_twist_ne_one h12 h3 0 0 _ hf,
    rep_torus_twist_pow_ne_one h12 h6 (by norm_num) 0 0 _ hf,
    rep_torus_twist_pow_ne_one h12 h6 (by norm_num) 0 0 _ hf⟩
  have hcomm := Subgroup.mem_center_iff.1 hc
    (Torus.modHom Surface.torusOrientation Torus.quarterTurnMatrix)
  rw [← map_mul, ← map_mul] at hcomm
  have hmat := Torus.modHom_injective Surface.torusOrientation hcomm
  have h00 : (Torus.quarterTurnMatrix * Torus.twistMatrix).1 0 0 =
      (Torus.twistMatrix * Torus.quarterTurnMatrix).1 0 0 := by rw [hmat]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h00
  simp [Torus.twistMatrix, Torus.quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- At a primitive twelfth root of unity the order of the image of the Dehn twist
`(z, w) ↦ (z * w, w)` of the torus is divisible by `4`: in the theory the twist acts with the
eigenvalues `1` and `-A ^ 3`, a primitive fourth root of unity. -/
theorem four_dvd_orderOf_rep_torus_twist {A : ℂˣ} (hA : IsPrimitiveRoot A 12)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    4 ∣ orderOf (rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f)) := by
  by_contra hk
  exact rep_torus_twist_pow_ne_one hA.pow_eq_one (pow_six_ne_one_and_pow_three_ne_neg_one hA).1 hk
    c d f hf (pow_orderOf_eq_one _)

/-- The parameter of the local form at the level `k = 3`.  The root of unity `-exp(iπ/(2k))` of
the level `k = 3` is a primitive twelfth root of unity, and there the quantum representation of
the torus sends no power of the class of the Dehn twist `(z, w) ↦ (z * w, w)` with exponent not
divisible by `4` to the identity. -/
theorem rep_torus_twist_pow_level_three_ne_one {j : ℕ} (hj : ¬4 ∣ j)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    rep Surface.torusOrientation ∅ (-(Circle.toUnits (Circle.exp (Real.pi / (2 * (3 : ℕ))))))
      c d (QuotientGroup.mk f) ^ j ≠ 1 := by
  have h6 : ((-(Circle.toUnits (Circle.exp (Real.pi / (2 * (3 : ℕ))))) : ℂˣ) : ℂ) ^ 6 = -1 := by
    rw [Units.val_neg, Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp,
      Even.neg_pow (by decide), ← Complex.exp_nat_mul]
    have : ((6 : ℕ) : ℂ) * (((Real.pi / (2 * (3 : ℕ)) : ℝ) : ℂ) * Complex.I) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  refine rep_torus_twist_pow_ne_one (Units.ext ?_) ?_ hj c d f hf
  · rw [Units.val_pow_eq_pow_val, Units.val_one, show (12 : ℕ) = 6 * 2 from rfl, pow_mul, h6]
    norm_num
  · rw [h6]
    norm_num

/-- A value on the torus.  Let `A ^ 6 = -1`, as for the primitive twelfth roots of unity, and let
`f` be the Dehn twist `(z, w) ↦ (z * w, w)` of the torus.  The bands of heights `[-1, 1]` over
the curves of slope `(0, 1)` and `(1, 1)` are framed links `K` and `K'` of the thickened torus;
the quantum representation of the class of `f` sends the class of `K` to the class of `K'`, and
this is another element of the operator space. -/
theorem exists_rep_torus_twist_apply_mk_ne {A : ℂˣ} (hA : (A : ℂ) ^ 6 = -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    ∃ K K' : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (punctured (∅ : Set (Circle × Circle)) × ℝ),
      shadow K = Skein.torusCurve 0 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      shadow K' = Skein.torusCurve 1 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f))
          (OperatorSpace.mk Surface.torusOrientation ∅ A c d K) =
        OperatorSpace.mk Surface.torusOrientation ∅ A c d K' ∧
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K' ≠
        OperatorSpace.mk Surface.torusOrientation ∅ A c d K := by
  have e : f = Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation x).symm)
  obtain ⟨K₁, hK₁⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_zero_left.2 isUnit_one : IsCoprime (0 : ℤ) 1) (a := -1) (b := 1) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime (1 : ℤ) 0) (a := -1) (b := 1) (by norm_num)
  obtain ⟨K₃, hK₃⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime (1 : ℤ) 1) (a := -1) (b := 1) (by norm_num)
  refine ⟨K₁, K₃, hK₁, hK₃, ?_, fun h => ?_⟩
  · refine rep_apply_mk Surface.torusOrientation ∅ A c d _ (preservesColours_empty d _) f rfl
      K₁ K₃ ?_
    rw [hK₃, hK₁, e, image_twist_torusCurve_prod_Icc]
  · have hinj := (linearIndependent_operatorSpace_torus c d hA hK₁ hK₂ hK₃).injective
    have h31 : (3 : Fin 4) = 1 := hinj h
    exact absurd h31 (by decide)

/-- The quarter turn of the torus is not sent to the identity.  Let `A ^ 6 = -1` and let `f` be
the quarter turn `(z, w) ↦ (w⁻¹, z)` of the torus.  It carries the band over the curve of slope
`(1, 0)` to the band over the curve of slope `(0, 1)`, and the classes of these two bands in the
operator space are linearly independent. -/
theorem rep_torus_quarterTurn_ne_one {A : ℂˣ} (hA : (A : ℂ) ^ 6 = -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1)) :
    rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f) ≠ 1 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation Torus.quarterTurnMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_quarterTurnMatrix_apply Surface.torusOrientation x).symm)
  obtain ⟨K₁, hK₁⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_zero_left.2 isUnit_one : IsCoprime (0 : ℤ) 1) (a := -1) (b := 1) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime (1 : ℤ) 0) (a := -1) (b := 1) (by norm_num)
  obtain ⟨K₃, hK₃⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime (1 : ℤ) 1) (a := -1) (b := 1) (by norm_num)
  intro h1
  have h2 : (rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f))
      (OperatorSpace.mk Surface.torusOrientation ∅ A c d K₂) =
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₁ := by
    refine rep_apply_mk Surface.torusOrientation ∅ A c d _ (preservesColours_empty d _) f rfl
      K₂ K₁ ?_
    rw [hK₁, hK₂, e, image_slDiffeo_torusCurve_prod_Icc]
    simp [Torus.quarterTurnMatrix]
  rw [h1] at h2
  have hinj := (linearIndependent_operatorSpace_torus c d hA hK₁ hK₂ hK₃).injective
  have h21 : (2 : Fin 4) = 1 := hinj h2
  exact absurd h21 (by decide)

/-- The modular group at the first level.  Let `A` be a primitive twelfth root of unity, `M` a
matrix of `SL(2, ℤ)` with entries `a`, `b`, `c`, `d`, and `f` the diffeomorphism
`(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus.  If `M` is neither `1` nor `-1` modulo
`4`, that is, neither `M` nor `-M` lies in the principal congruence subgroup `Γ(4)`, then the
quantum representation does not send the class of `f` to the identity: for one of the slopes
`(1, 0)`, `(0, 1)`, `(1, 1)`, the band over the curve of this slope and its image under `f` have
different total self-linking numbers modulo `4` in `ℝ³`. -/
theorem rep_torus_ne_one_of_notMem_gamma_four {A : ℂˣ} (hA : IsPrimitiveRoot A 12)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hM : M ∉ CongruenceSubgroup.Gamma 4) (hM' : -M ∉ CongruenceSubgroup.Gamma 4)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 ^ M 0 0 * x.2 ^ M 0 1, x.1 ^ M 1 0 * x.2 ^ M 1 1)) :
    rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f) ≠ 1 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation M :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_apply Surface.torusOrientation M x).symm)
  rw [e]
  exact rep_torus_slDiffeo_ne_one_of_linkingValue c d (Skein.linkingFunctional ℂ A hA.pow_eq_one)
    hA.pow_eq_one (pow_six_ne_one_and_pow_three_ne_neg_one hA).1
    (Skein.linkingFunctional_mk ℂ A hA.pow_eq_one) hM hM'

/-- The operator space of the torus is not spanned by the identity operator.  Let `A ^ 12 = 1`
and `A ^ 3 ≠ -1`.  Not every element of the operator space of the torus is a multiple of the
class of the empty link: every mapping class fixes that class, and the Dehn twist is not sent to
the identity. -/
theorem not_forall_exists_eq_smul_mk_empty_torus {A : ℂˣ} (hA : A ^ 12 = 1)
    (hA3 : (A : ℂ) ^ 3 ≠ -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    ¬∀ x : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d,
      ∃ a : ℂ, x = a • OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅ :=
  not_forall_exists_eq_smul_mk_empty_torus_of_linkingValue hA hA3 c d
    (Skein.linkingFunctional ℂ A hA) (Skein.linkingFunctional_mk ℂ A hA)

/-- The order of the image of the Dehn twist at the level `r = 3`.  At a primitive `4r`-th root
of unity with `r = 3` the quantum representation of the torus sends the class of the Dehn twist
`(z, w) ↦ (z * w, w)`, a class of infinite order, to an automorphism of order exactly `4`: in
the theory the twist acts with the eigenvalues `1` and `-A ^ 3`, a primitive fourth root of
unity, and the conjugation by it has order `4`. -/
theorem orderOf_rep_torus_twist_of_level_three {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * 3))
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    orderOf (rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f)) = 4 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation x).symm)
  rw [e]
  exact orderOf_rep_torus_twist A ((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA) c d

/-- The kernel on the modular group at the level `r = 3`.  Let `A` be a primitive `4r`-th root
of unity with `r = 3`, `M` a matrix of `SL(2, ℤ)` with entries `a`, `b`, `c`, `d`, and `f` the
diffeomorphism `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus.  The quantum
representation sends the class of `f` to the identity exactly when `M` is congruent to `1` or
to `-1` modulo `4`: the image of the modular group is the finite group `PSL(2, ℤ/4)`, as for the
representation of the theory on the two-dimensional space of the torus. -/
theorem rep_torus_eq_one_iff_of_level_three {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * 3))
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 ^ M 0 0 * x.2 ^ M 0 1, x.1 ^ M 1 0 * x.2 ^ M 1 1)) :
    rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f) = 1 ↔
      M ∈ CongruenceSubgroup.Gamma 4 ∨ -M ∈ CongruenceSubgroup.Gamma 4 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation M :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_apply Surface.torusOrientation M x).symm)
  rw [e]
  exact rep_torus_slDiffeo_eq_one_iff A ((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA) c d M

/-- The elliptic involution acts trivially.  At every parameter `A` the quantum representation
of the torus sends the class of the elliptic involution `(z, w) ↦ (z⁻¹, w⁻¹)`, which generates
the centre of the mapping class group, to the identity: it maps every simple closed curve to
itself. -/
theorem rep_torus_ellipticInvolution (A : ℂˣ)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1⁻¹, x.2⁻¹)) :
    rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f) = 1 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation (-1) :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans (by
      rw [Torus.slDiffeo_apply]
      simp))
  rw [e]
  exact rep_torus_slDiffeo_neg_one A c d

/-- The framed links of the thickened torus without marked points. -/
abbrev TorusLink : Type :=
  Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (Circle × Circle)) × ℝ)

/-- The matrix model at the level `r = 3`.  At a primitive `4r`-th root of unity with `r = 3`
identify the operator space of the torus with the `2 × 2` matrices, the endomorphisms of the
vector space of the torus with one basis vector for each of the colours `0` and `1`, by a linear
isomorphism sending the empty link to the identity matrix and stacks of links to products.  It
can be chosen so that the quantum representation of the Dehn twist `(z, w) ↦ (z * w, w)` is the
conjugation by the diagonal matrix with the entries `1` and `-A³`, the twist coefficients of the
two colours, and the quantum representation of the quarter turn `(z, w) ↦ (w⁻¹, z)` is the
conjugation by the matrix with rows `(1, -1)` and `(-1, -1)`, the values of the Hopf link
coloured by `0` and `1`. -/
theorem exists_linearEquiv_matrix_rep_torus_of_level_three {A : ℂˣ}
    (hA : IsPrimitiveRoot A (4 * 3))
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (f g : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2))
    (hg : ∀ x : Circle × Circle, (g : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1)) :
    ∃ Θ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ≃ₗ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ,
      Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅) = 1 ∧
      (∀ L₁ L₂ : TorusLink,
        Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d (L₁.stack L₂)) =
          Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d L₁) *
            Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d L₂)) ∧
      (∀ x, Θ ((rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk f)) x) =
        !![1, 0; 0, -(A : ℂ) ^ 3] * Θ x * !![1, 0; 0, -(A : ℂ) ^ 3]⁻¹) ∧
      ∀ x, Θ ((rep Surface.torusOrientation ∅ A c d (QuotientGroup.mk g)) x) =
        !![1, -1; -1, -1] * Θ x * !![1, -1; -1, -1]⁻¹ := by
  have ef : f = Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation x).symm)
  have eg : g = Torus.slDiffeo Surface.torusOrientation Torus.quarterTurnMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hg x).trans
      (Torus.slDiffeo_quarterTurnMatrix_apply Surface.torusOrientation x).symm)
  obtain ⟨Θ, h1, h2, -, -, h5, h6⟩ := OperatorSpace.exists_linearEquiv_matrix_torus A
    ((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA) c d
  rw [ef, eg]
  exact ⟨Θ, h1, h2, h5, h6⟩

end Torus

section Annulus

open Surface.AnnulusSpin

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) (A : ℂˣ)
  (c : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) → ℕ)
  (d : Circle × Set.Icc (0 : ℝ) 1 → ℕ)

/-- Twists along the boundary act trivially.  On the annulus `Circle × [0, 1]` mark the `n ≥ 1`
points `(z, 1 / 2)` with `z ^ n = 1` of the middle circle, with any colours.  The spin by `m`
whole turns rotates the circle at height `t` by the angle `2π m` times a bump profile, equal to
`1` on the middle circle and `0` near the boundary: it is a product of twists along the two
boundary circles and fixes every marked point.  Its mapping class goes to the identity of the
operator space: in the theory a twist along a boundary circle acts by a scalar. -/
theorem rep_mk_spin_intCast {n : ℕ} (hn : n ≠ 0) (m : ℤ)
    (f : Surface.diffeoGroup o (marked n))
    (hf : (f : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = spin m)
    (hφ : ∀ g : Surface.diffeoGroup o (marked n),
      (QuotientGroup.mk g : Surface.Mod o (marked n)) = QuotientGroup.mk f →
        ∀ p ∈ marked n, d ((g : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) p) =
          d p) :
    rep o (marked n) A c d (QuotientGroup.mk f) hφ = 1 :=
  (rep_isInducedBy hφ).eq_one_of_spin_intCast o hn m f rfl hf

/-- A class of infinite order with an image of finite order.  On the annulus with the `n ≥ 1`
marked points `(z, 1 / 2)`, `z ^ n = 1`, of the middle circle, the spin by one `n`-th of a turn
permutes the marked points cyclically, and its mapping class has infinite order: its `n`-th
power is the spin by one turn.  When its class is in the domain, as when all marked points have
one colour, the `n`-th power of its image is the identity. -/
theorem rep_mk_spin_one_div_pow {n : ℕ} (hn : n ≠ 0) (f : Surface.diffeoGroup o (marked n))
    (hf : (f : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = spin (1 / n))
    (hφ : ∀ g : Surface.diffeoGroup o (marked n),
      (QuotientGroup.mk g : Surface.Mod o (marked n)) = QuotientGroup.mk f →
        ∀ p ∈ marked n, d ((g : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) p) =
          d p) :
    rep o (marked n) A c d (QuotientGroup.mk f) hφ ^ n = 1 ∧
      ¬IsOfFinOrder (QuotientGroup.mk f : Surface.Mod o (marked n)) := by
  refine ⟨(rep_isInducedBy hφ).pow_eq_one_of_spin_one_div o hn f rfl hf, ?_⟩
  have e : f = ⟨spin (1 / n), spin_one_div_mem_diffeoGroup o hn⟩ := Subtype.ext hf
  rw [e]
  exact not_isOfFinOrder_mk_spin o hn

/-- The domain on the annulus.  When the `n ≥ 1` marked points of the middle circle all have
one colour, every mapping class is in the domain of the quantum representation; when the
marked point `(1, 1 / 2)` and the next one, `(exp (2π i / n), 1 / 2)`, have different colours,
the class of the spin by one `n`-th of a turn, which moves the first to the second, is not. -/
theorem forall_apply_eq_of_forall_eq_and_not_forall_spin {n : ℕ}
    (f : Surface.diffeoGroup o (marked n))
    (hf : (f : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = spin (1 / n)) :
    ((∀ p ∈ marked n, ∀ q ∈ marked n, d p = d q) →
      ∀ (φ : Surface.Mod o (marked n)) (g : Surface.diffeoGroup o (marked n)),
        (QuotientGroup.mk g : Surface.Mod o (marked n)) = φ → ∀ p ∈ marked n,
          d ((g : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) p) = d p) ∧
    (d (Circle.exp (2 * Real.pi / n), (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ≠
        d ((1 : Circle), (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) →
      ¬∀ g : Surface.diffeoGroup o (marked n),
        (QuotientGroup.mk g : Surface.Mod o (marked n)) = QuotientGroup.mk f → ∀ p ∈ marked n,
          d ((g : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) p) = d p) :=
  ⟨fun h φ => preservesColours_of_forall_eq h φ,
    fun h => not_preservesColours_mk_spin_one_div o h f hf⟩

end Annulus

section OtherDimension

/-- Outside the surfaces, an example: on the disjoint union of two lines, a manifold of dimension
one, the exchange of the two lines is a mapping class that is not trivial and goes to the
identity. -/
theorem rep_mk_sumSwap_eq_one (A : ℂˣ)
    (c : ConnectedComponents (𝓘(ℝ, ℝ).boundary (ℝ ⊕ ℝ)) → ℕ) (d : ℝ ⊕ ℝ → ℕ) :
    rep (Manifold3.realLine.sum Manifold3.realLine) ∅ A c d
        (QuotientGroup.mk (Surface.sumSwap Manifold3.realLine)) = 1 ∧
    (QuotientGroup.mk (Surface.sumSwap Manifold3.realLine) :
        Surface.Mod (Manifold3.realLine.sum Manifold3.realLine) (∅ : Set (ℝ ⊕ ℝ))) ≠ 1 := by
  have : Nonempty (punctured (∅ : Set (ℝ ⊕ ℝ))) := ⟨⟨Sum.inl 0, by simp [mem_punctured]⟩⟩
  exact ⟨rep_eq_one_of_finrank_ne_two _ ∅ A c d (by rw [Module.finrank_self]; norm_num) _ _,
    Surface.mk_sumSwap_ne_one _⟩

end OtherDimension

end QuantumRep

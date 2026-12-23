import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.HeegaardFloer.Holomorphic.Orientation.Sanity
import Canon.Lemmas.SharedLemmasB.FilledDiagram
import Canon.Lemmas.FloerApplications.Sutured.GenericPathsAnd
import Canon.Lemmas.FloerApplications.Sutured.GenericPathsNear
import Canon.Lemmas.FloerApplications.Sutured.IsolatedGenerator
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.FurtherTheory.SuturedOrientations.CompletePaths
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Splitting
import Canon.Lemmas.FloerTheory.SuturedPath.Neighbourhood
import Canon.Lemmas.FloerTheory.SuturedTests.GenericNonconstant
import Canon.Lemmas.FloerTheory.SuturedTests.IndependentGeneric
import Canon.Lemmas.FloerTheory.SuturedTests.ModTwoPair
import Canon.Lemmas.FloerTheory.SuturedTests.OuterMultiplicity
import Canon.Lemmas.FloerTheory.SuturedTests.ShrunkData
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.NearlySymmetricPlane
import Canon.Lemmas.HeegaardFloer.TorusShear
import Canon.Lemmas.FurtherNotions.SuturedPaths.FiniteCounts
import Canon.Lemmas.FurtherNotions.SuturedPaths.Square
import Canon.Lemmas.Sutured.CountedNonneg
import Canon.Lemmas.Sutured.HomologyEndpoints
import Canon.Lemmas.Sutured.ModTwoReduction
import Canon.Lemmas.Sutured.Orientations.Equivalent
import Canon.Models.FloerTheory.SuturedOddCount.Count
import Canon.Models.FloerTheory.SuturedShellCount.ModTwo
import Canon.Models.FloerTheory.SuturedShellCount.Spinc
import Canon.Models.FloerTheory.SuturedShellSigns.RoundedHomology
import Canon.Models.FurtherNotions.ShellClasses
import Canon.Sutured.Diagram.Sanity
import Canon.Sutured.Floer
import Canon.Sutured.GeneratorSpinc
import Canon.Sutured.GeneratorSpinc.Sanity
import Canon.Sutured.Models.BallSpinc
import Canon.Sutured.Models.ShellBigon
import Canon.Sutured.Models.ShellDiagram
import Canon.Sutured.Models.SolidTorusDiagram
import Canon.Sutured.Models.SolidTorusSpinc
import Canon.Sutured.Models.Stabilised.Diagram
import Canon.Lemmas.FloerTheory.SuturedTests.PathValue

/-!
# Tests for sutured Floer homology

For the diagram of the ball without circles the symmetric product is a point, there is one
generator and no disk of Maslov index one.  So the homology is `ℤ`, that modulo two is `F₂`, the
summand of the class of the field is everything, and `ℤ` is the sutured Floer homology of the
ball with one suture.  On the diagram of the shell with two crossing circles the class of an inner
bigon is counted.

For every diagram the data have tamed paths that can be varied, generic properties are closed
under conjunction, coherent systems exist and two of them differ by one sign on each class, so
that equivalent systems give one group, and the homology is the sum of its `Spin^c` summands.  A
system is known from its signs on a complete set of paths and on the periodic classes at one
generator.  The stabilised diagram of the ball, with one circle of each kind, has homology `ℤ` as
that without circles.

On the crossed diagram of the shell both bigons have one disk: modulo two they cancel, and over
`ℤ` two systems that are not equivalent give `ℤ ⊕ ℤ` and `ℤ/2`.  On the solid torus two
structures have the summands `ℤ` and zero, and the empty manifold has `ℤ` and not the zero group.
On an annulus with four crossings one bigon makes the differential modulo two non-zero.

Generic paths near `Sym(j)` are given by those of all nearly symmetric structures.  A diagram inside
one of a closed manifold, as when a ball is removed, has the same generic paths, and the systems of
orientations of the closed diagram restrict to it.
-/

namespace Sutured.Test

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

noncomputable section

section Shorthand

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {δ : SuturedManifold o} {D : BalancedDiagram δ}

/-- The generators with the structure `s`. -/
abbrev spincGenerators (D : BalancedDiagram δ) (s : δ.Spinc) : Set D.Generator :=
  {x | D.IsGeneratorSpinc x s}

/-- The homotopy classes of disks from one generator to another. -/
abbrev DiskClass (x y : D.Generator) :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y

variable [Nonempty D.Surface] {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {x y : D.Generator}

/-- The disks in the class `φ` for the path `J`. -/
abbrev disks (J : T.Path) (φ : DiskClass x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : D.SymProduct) y φ

/-- The class `φ` has multiplicity one at the point `p` off the circles, and Maslov index one. -/
def IsBigonAt (p : D.Surface) (φ : DiskClass x y) : Prop :=
  p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∧
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ 1 ∧
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 1

/-- `b` frames the operator of `r` at the path `J`, and `r` represents the class `φ`: these are the
operators to which a system of orientations gives signs. -/
def IsFramedOver (J : T.Path) (φ : DiskClass x y) (r : StripRep D.size D.SymProduct)
    (b : StripBorder D.size) : Prop :=
  r.IsOver φ ∧ b.IsFraming (r.operator J.1) (stripSections D.size) (stripTargets D.size)
    (stripForms D.size)

/-- Two systems of orientations give one sign to some framed operator over the class `φ`. -/
def AgreeSomewhere (or or' : T.Orientations) (φ : DiskClass x y) : Prop :=
  ∃ (J : T.Path) (r : StripRep D.size D.SymProduct) (b : StripBorder D.size),
    IsFramedOver J φ r b ∧ or.sign φ J.1 r b = or'.sign φ J.1 r b

end Shorthand

/-- In dimension zero, by whatever name, the signs of determinants are a coherent system. -/
def zeroDimOrientation {d : ℕ} (hd : d = 0) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (Tα Tβ : Set X) :
    CoherentOrientation 𝒥 Tα Tβ := by
  subst hd
  exact PointOrientation.pointOrientation 𝒥 Tα Tβ

/-- In dimension zero, by whatever name, the signed homology is free on the generators. -/
theorem nonempty_signedHomology_zeroDim {d : ℕ} (hd : d = 0) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (G : Set ↥(Tα ∩ Tβ)) :
    Nonempty (o.signedHomology J P G ≃+ (↥G →₀ ℤ)) := by
  subst hd
  exact OrientationTest.nonempty_signedHomology_equiv 𝒥 Tα Tβ o J P G

instance : IsEmpty (Fin ballDiagram.size) := inferInstanceAs (IsEmpty (Fin 0))

instance : Subsingleton ballDiagram.SymProduct :=
  ⟨fun x y => (eq_emptyTuple x).trans (eq_emptyTuple y).symm⟩

instance : Nonempty ballDiagram.Surface := inferInstanceAs (Nonempty ℂ)

/-- Example: data for nearly symmetric structures on the diagram of the ball. -/
def ballFloerData : SurfaceFloerData (Set.range ∘ ballDiagram.lower) (Set.range ∘ ballDiagram.upper)
    where
  marked := ({0} : Set ℂ)
  nearDiagonal := ∅
  metric := NearlySymmetricPlane.planeMetric
  exists_isNearlySymmetric := by
    refine ⟨complexStructure ballDiagram.SymProduct, ⟨finite_singleton _,
      disjoint_iUnion_right.2 fun k => k.elim0, isOpen_empty, ?_, ?_, empty_disjoint _,
      fun p v w => NearlySymmetricPlane.planeMetric_mul_I p v w⟩, ⟨fun s _ p v => ?_, ?_⟩,
      fun _ _ x hx => hx.elim, fun _ _ _ _ v _ hv => absurd (Subsingleton.elim _ _) hv⟩
    · rintro - ⟨p, hp, rfl⟩
      exact (hp fun i => i.elim0).elim
    · rintro - ⟨p, ⟨k, -⟩, rfl⟩
      exact k.elim0
    · exact Subsingleton.elim (α := Fin 0 → ℂ) _ _
    · exact contMDiffOn_const.congr fun a _ =>
        show _ = (⟨emptyTuple, 0⟩ : TangentBundle 𝓘(ℝ, Fin ballDiagram.size → ℂ)
            ballDiagram.SymProduct) from
          Bundle.TotalSpace.ext (Subsingleton.elim _ _)
            (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))
  meetsEveryRegion := fun x _ => ⟨(0 : ℂ), rfl, by
    have h : (⋃ k, (range ∘ ballDiagram.lower) k ∪ (range ∘ ballDiagram.upper) k)ᶜ =
        (univ : Set ballDiagram.Surface) := compl_univ_iff.2
          (iUnion_eq_empty.2 fun k : Fin 0 => k.elim0)
    rw [h, connectedComponentIn_univ]
    exact eq_univ_iff_forall.1
      ((show PreconnectedSpace ℂ from inferInstance).connectedComponent_eq_univ x) _⟩
  exists_compact := ⟨∅, isCompact_empty, fun _ h => h.choose.elim0⟩
  disjoint_closure := by simp

/-- Example: the coherent orientation by determinants. -/
def ballOrientations : ballFloerData.Orientations :=
  zeroDimOrientation (d := ballDiagram.size) rfl _ _ _

instance : Unique ballDiagram.Generator := ⟨⟨ballGenerator⟩, eq_ballGenerator⟩

/-- The homology of the diagram of the ball is `ℤ`, for every path. -/
theorem nonempty_homology_equiv
    (J : ballFloerData.Path) :
    Nonempty (ballFloerData.homology J ballOrientations univ ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_signedHomology_zeroDim (d := ballDiagram.size) rfl ballOrientations J.1
    ballDiagram.IsCounted univ
  have : Unique ↥(univ : Set ballDiagram.Generator) :=
    ⟨⟨⟨ballGenerator, trivial⟩⟩, fun x => Subtype.ext (eq_ballGenerator x)⟩
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv ℤ ℤ default).toAddEquiv⟩

/-- The summand of the class of the field is `ℤ`. -/
theorem nonempty_spincHomology_equiv
    (J : ballFloerData.Path) :
    Nonempty (ballFloerData.spincHomology J ballOrientations ballSpinc ≃+ ℤ) := by
  have h : {x : ballDiagram.Generator | ballDiagram.IsGeneratorSpinc x ballSpinc} = univ :=
    eq_univ_of_forall fun x => (isGeneratorSpinc_iff x _).2 rfl
  unfold SurfaceFloerData.spincHomology
  rw [h]
  exact nonempty_homology_equiv J

/-- The other summands vanish. -/
theorem subsingleton_spincHomology
    (J : ballFloerData.Path)
    {s : ballSutured.Spinc}
    (hs : s ≠ ballSpinc) :
    Subsingleton (ballFloerData.spincHomology J ballOrientations s) := by
  obtain ⟨e⟩ := nonempty_signedHomology_zeroDim (d := ballDiagram.size) rfl ballOrientations J.1
    ballDiagram.IsCounted {x | ballDiagram.IsGeneratorSpinc x s}
  have : IsEmpty ↥{x : ballDiagram.Generator | ballDiagram.IsGeneratorSpinc x s} :=
    ⟨fun x => hs ((isGeneratorSpinc_iff x.1 s).1 x.2)⟩
  exact e.toEquiv.subsingleton

/-- Without circles a disk has no Maslov index but zero. -/
theorem eq_zero_of_hasMaslovIndex {a b : Fin ballDiagram.size → Set ballDiagram.Surface}
    {x y : ballDiagram.SymProduct} {u : C(Metric.closedBall (0 : ℂ) 1, ballDiagram.SymProduct)}
    {μ : ℤ} (h : HasMaslovIndex SymmetricProductSpace.mk a b x y u μ) : μ = 0 := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, -, hα, hβ, ⟨_, _, _, -, -, rfl⟩, ⟨_, _, _, -, -, rfl⟩, h⟩ := h
  have key : ∀ {c : Fin ballDiagram.size → Set ballDiagram.Surface} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ},
      t₀ ≤ t₁ → IsBoundaryAngle SymmetricProductSpace.mk c u Ψ t₀ t₁ ϑ → ϑ t₁ = ϑ t₀ := by
    rintro c t₀ t₁ ϑ ht ⟨hc, P, τ, D, hD⟩
    have hr : ϑ '' Icc t₀ t₁ ⊆ range fun n : ℤ => (n : ℝ) * (2 * Real.pi) := by
      rintro - ⟨t, htI, rfl⟩
      obtain ⟨-, -, hd, -, hsq⟩ := hD t htI
      rw [Matrix.det_isEmpty] at hd
      rw [hd] at hsq
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
        (show Complex.exp (ϑ t * Complex.I) = 1 by simpa using hsq.symm)
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp at this
      linarith
    exact (Countable.isTotallyDisconnected ((countable_range _).mono hr) _ subset_rfl
      (isPreconnected_Icc.image _ hc)) ⟨t₁, right_mem_Icc.2 ht, rfl⟩ ⟨t₀, left_mem_Icc.2 ht, rfl⟩
  rw [key (by linarith [Real.pi_pos]) hα, key (by linarith [Real.pi_pos]) hβ] at h
  simp [Real.pi_ne_zero] at h
  exact h

/-- No class is counted. -/
theorem not_isCounted (x y : ballDiagram.Generator) (φ) : ¬ ballDiagram.IsCounted x y φ := by
  intro h
  obtain ⟨u, -, -, hu⟩ := (h.1 1).2 rfl
  exact one_ne_zero (eq_zero_of_hasMaslovIndex hu)

/-- The homology modulo two of the diagram of the ball has dimension one. -/
theorem finrank_homologyModTwo
    (J : ballFloerData.Path) :
    Module.finrank (ZMod 2) (ballDiagram.homologyModTwo ballFloerData J) = 1 := by
  have h : (fun x : ballDiagram.Generator => ∑ᶠ y : ballDiagram.Generator, Finsupp.single y
      (diskCount SymmetricProductSpace.mk (range ∘ ballDiagram.lower)
        (range ∘ ballDiagram.upper) J.1
        (x : ballDiagram.SymProduct) (y : ballDiagram.SymProduct) (ballDiagram.IsCounted x y))) =
      0 := by
    funext x
    have : ∀ y : ballDiagram.Generator, diskCount SymmetricProductSpace.mk
        (range ∘ ballDiagram.lower) (range ∘ ballDiagram.upper) J.1 (x : ballDiagram.SymProduct)
          (y : ballDiagram.SymProduct) (ballDiagram.IsCounted x y) = 0 := fun y =>
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => not_isCounted x y φ hφ.2
    simp [this]
  unfold BalancedDiagram.homologyModTwo differentialHomology
  rw [h, Finsupp.linearCombination_zero]
  have hb : (LinearMap.range (0 : (ballDiagram.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      (ballDiagram.Generator →₀ ZMod 2))).comap
        (LinearMap.ker (0 : (ballDiagram.Generator →₀ ZMod 2) →ₗ[ZMod 2]
          (ballDiagram.Generator →₀ ZMod 2))).subtype = ⊥ := by
    simp [LinearMap.range_zero, Submodule.comap_bot]
  refine (((Submodule.quotEquivOfEqBot _ hb).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).trans
      (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2)
        (default : ballDiagram.Generator))).finrank_eq.trans ?_
  exact Module.finrank_self _

/-- A property of every path holds for a generic one. -/
theorem holdsForGenericPath_of_forall
    {P : ballFloerData.Path → Prop} (h : ∀ J, P J) :
    ballFloerData.HoldsForGenericPath P :=
  ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun J _ =>
    have ⟨p, hp, _⟩ := ballFloerData.existsUnique_path_eqOn
      (J := J.1) ⟨J.2.1, fun s hs => (J.2.2 s hs).1⟩
    ⟨p, hp, h p⟩⟩

/-- The path at the complex structure is a path of nearly symmetric structures. -/
theorem complexStructurePath_mem_paths :
    complexStructurePath ballDiagram.SymProduct ∈ ballFloerData.paths := by
  obtain ⟨J, hJ⟩ := ballFloerData.exists_isNearlySymmetric
  have : J = complexStructure ballDiagram.SymProduct := funext fun x =>
    ContinuousLinearMap.ext fun v => Subsingleton.elim (α := Fin 0 → ℂ) _ _
  subst this
  exact ⟨⟨hJ.2, fun s _ => hJ⟩, fun _ => rfl⟩

/-- An impossible property does not hold for a generic path. -/
theorem not_holdsForGenericPath_false :
    ¬ ballFloerData.HoldsForGenericPath fun _ => False := by
  rintro ⟨U, -, hU, G, -, hG, hP⟩
  obtain ⟨⟨hp, hs⟩, -⟩ := complexStructurePath_mem_paths
  have : Nonempty ↥(nearlySymmetricPaths SymmetricProductSpace.mk ballFloerData.nearDiagonal
      ballFloerData.metric (ballFloerData.structures ∩ U)) :=
    ⟨⟨_, hp, fun s hs' => ⟨hs s hs', hU⟩⟩⟩
  obtain ⟨J, hJ⟩ := hG.nonempty
  obtain ⟨p, -, hp⟩ := hP J hJ
  exact hp

/-- Example: `ℤ` is the sutured Floer homology of the ball with one suture. -/
theorem isSFH_ball : ballSutured.IsSFH ℤ :=
  ⟨ballDiagram, isAdmissible_ballDiagram, Or.inr ⟨inferInstance, ballFloerData, ballOrientations,
    holdsForGenericPath_of_forall nonempty_homology_equiv⟩⟩

/-- Every coherent system is equivalent to itself. -/
theorem areEquivalentOrientations_refl (o : ballFloerData.Orientations) :
    ballFloerData.AreEquivalentOrientations o o :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Example: equivalence of systems of orientations constrains some framed operator over a class
from a generator to itself, and every system is equivalent to itself. -/
theorem exists_areEquivalentOrientations_self :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
        (or : T.Orientations) (x : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : D.SymProduct) x)
      (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct) (r : StripRep D.size D.SymProduct)
        (b : StripBorder D.size),
      J ∈ T.paths ∧ r.IsOver φ ∧
        b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
          (stripForms D.size) ∧ T.AreEquivalentOrientations or or := by
  obtain ⟨φ, r, b, hr, hb⟩ := PointOrientation.exists_isFraming_zeroDim (d := ballDiagram.size)
    rfl ballGenerator
    (complexStructurePath ballDiagram.SymProduct)
  exact ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram, inferInstance,
    ballFloerData,
    ballOrientations, ballGenerator, φ, _, r, b, complexStructurePath_mem_paths, hr, hb,
    areEquivalentOrientations_refl _⟩

/-- In dimension zero, by whatever name, over a point the laws leave no choice of signs: gluing
the constant disk to itself makes the empty framing positive. -/
theorem sign_eq_sign_zeroDim {d : ℕ} (hd : d = 0) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Subsingleton X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o o' : CoherentOrientation 𝒥 Tα Tβ) {x : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) x)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ 𝒥) {r : StripRep d X} (hr : r.IsOver φ)
    {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ J r b = o'.sign φ J r b := by
  subst hd
  have hop := PointOrientation.operator_eq r J
  suffices h : ∀ o : CoherentOrientation 𝒥 Tα Tβ,
      o.sign φ J r b = PointOrientation.nullSign b from (h o).trans (h o').symm
  intro o
  have : Subsingleton (StripRep 0 X) := inferInstanceAs (Subsingleton ((ℝ × ℝ → X) × _ × _ × _))
  rw [hop] at hb
  have h0 : PointOrientation.emptyBorder.IsFraming (r.operator J) (stripSections 0)
      (stripTargets 0) (stripForms 0) := hop ▸ PointOrientation.isFraming_empty
  have key : ∀ b', b'.IsFraming PointOrientation.nullOperator (stripSections 0) (stripTargets 0)
      (stripForms 0) → o.sign φ J r b' =
        o.sign φ J r PointOrientation.emptyBorder * PointOrientation.nullSign b' := fun b' hb' => by
    have := o.sign_mul_relSign φ J r _ b' hJ hr h0 (hop ▸ hb')
    rwa [hop] at this
  have he : PointOrientation.nullSign PointOrientation.emptyBorder = 1 :=
    PointOrientation.relSign_self_null PointOrientation.isFraming_empty
  obtain ⟨T₀, hT⟩ := o.sign_glue φ φ J r r PointOrientation.emptyBorder PointOrientation.emptyBorder
    0 hJ hr hr (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩) (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩) (fun _ _ => Subsingleton.elim _ _) h0 h0
  have hglue := hT T₀ le_rfl φ ((Subsingleton.elim (r.glue r T₀) r).symm ▸ hr)
  rw [PointOrientation.transport_eq, PointOrientation.transport_eq,
    Subsingleton.elim (r.glue r T₀) r,
    key _ (PointOrientation.nullSign_append PointOrientation.isFraming_empty
      PointOrientation.isFraming_empty).1,
    (PointOrientation.nullSign_append PointOrientation.isFraming_empty
      PointOrientation.isFraming_empty).2, he] at hglue
  rcases o.sign_eq_one_or φ J r _ hJ hr h0 with h | h
  · rw [key b hb, h, one_mul]
  · rw [h] at hglue
    norm_num at hglue

/-- Example: over some data, with a framed operator over a class from a generator to itself, there
are systems of orientations and all of them are equivalent. -/
theorem exists_forall_areEquivalentOrientations :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
      (x : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : D.SymProduct) x)
      (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)
      (r : StripRep D.size D.SymProduct) (b : StripBorder D.size),
      J ∈ T.paths ∧ r.IsOver φ ∧
        b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
          (stripForms D.size) ∧
        Nonempty T.Orientations ∧
        ∀ or or' : T.Orientations, T.AreEquivalentOrientations or or' := by
  obtain ⟨φ, r, b, hr, hb⟩ := PointOrientation.exists_isFraming_zeroDim (d := ballDiagram.size)
    rfl ballGenerator
    (complexStructurePath ballDiagram.SymProduct)
  exact ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram, inferInstance,
    ballFloerData,
    ballGenerator, φ, _, r, b, complexStructurePath_mem_paths, hr, hb,
    ⟨ballOrientations⟩, fun or or' _ φ _ _ _ hJ hr hb =>
      sign_eq_sign_zeroDim (d := ballDiagram.size) rfl or or' φ hJ hr hb⟩

/-- The marked points are finite. -/
theorem finite_marked : ∀ T : SurfaceFloerData (S := ℂ) (d := 0) Fin.elim0 Fin.elim0,
    T.marked.Finite := fun T => by
  obtain ⟨J, h⟩ := T.exists_isNearlySymmetric
  exact h.1.1

/-- The open set reaches the ends of the surface. -/
theorem exists_large_mem_nearDiagonal : ∀ T : SurfaceFloerData (S := ℂ) (d := 1) (fun _ => ∅)
    (fun _ => ∅),
      ∃ p : Fin 1 → ℂ, 1 ≤ ‖p 0‖ ∧ SymmetricProductSpace.mk p ∈ T.nearDiagonal := fun T => by
  obtain ⟨K, hK, h⟩ := T.exists_compact
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨fun _ => ((max R 1 + 1 : ℝ) : ℂ), ?_, h _ ⟨0, fun hk => ?_⟩⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_max_right R 1]
  · have := mem_closedBall_zero_iff.1 (hR hk)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    linarith [le_max_left R 1]

/-- The closure of the open set stays off the tori: with a point as both curves it is not dense,
so near that point the structures of the data are free to vary. -/
theorem not_dense_nearDiagonal :
    ∀ T : SurfaceFloerData (S := ℂ) (d := 1) (fun _ => {0}) (fun _ => {0}),
      ¬ Dense T.nearDiagonal := fun T h => by
  have h0 : SymmetricProductSpace.mk (fun _ : Fin 1 => (0 : ℂ)) ∈
      torus (fun _ : Fin 1 => ({0} : Set ℂ)) := ⟨_, fun _ => rfl, rfl⟩
  have := T.disjoint_closure
  rw [h.closure_eq, univ_disjoint] at this
  exact (this ▸ Or.inl h0 : SymmetricProductSpace.mk (fun _ : Fin 1 => (0 : ℂ)) ∈ (∅ : Set _)).elim

/-- The closure of the open set stays off each of the two tori, also where they do not meet: with
the circles of radius one and two as the curves the open set is not dense. -/
theorem not_dense_nearDiagonal_circles :
    ∀ T : SurfaceFloerData (S := ℂ) (d := 1) (fun _ => Metric.sphere 0 1)
        (fun _ => Metric.sphere 0 2), ¬ Dense T.nearDiagonal := fun T h => by
  have h1 : SymmetricProductSpace.mk (fun _ : Fin 1 => (1 : ℂ)) ∈
      torus (fun _ : Fin 1 => Metric.sphere (0 : ℂ) 1) := ⟨_, fun _ => by simp, rfl⟩
  have := T.disjoint_closure
  rw [h.closure_eq, univ_disjoint] at this
  exact (this ▸ Or.inl h1 : SymmetricProductSpace.mk (fun _ : Fin 1 => (1 : ℂ)) ∈ (∅ : Set _)).elim

/-- The closure of the open set stays off the torus of each family, also when the other family has
no points: with a point as the only curve the open set is not dense. -/
theorem not_dense_nearDiagonal_one_family :
    (∀ T : SurfaceFloerData (S := ℂ) (d := 1) (fun _ => {0}) (fun _ => ∅),
        ¬ Dense T.nearDiagonal) ∧
      ∀ T : SurfaceFloerData (S := ℂ) (d := 1) (fun _ => ∅) (fun _ => {0}),
        ¬ Dense T.nearDiagonal := by
  have h0 : SymmetricProductSpace.mk (fun _ : Fin 1 => (0 : ℂ)) ∈
      torus (fun _ : Fin 1 => ({0} : Set ℂ)) := ⟨_, fun _ => rfl, rfl⟩
  exact ⟨fun T h => disjoint_left.1 T.disjoint_closure (h _) (Or.inl h0),
    fun T h => disjoint_left.1 T.disjoint_closure (h _) (Or.inr h0)⟩

/-- Example: the plane with one point, without curves, and everything as the open set. -/
def planeFloerData : SurfaceFloerData (S := ℂ) (d := 1) (fun _ => ∅) (fun _ => ∅) where
  marked := {0}
  nearDiagonal := univ
  metric := NearlySymmetricPlane.planeMetric
  exists_isNearlySymmetric := ⟨complexStructure _,
    ⟨finite_singleton _, by simp, isOpen_univ, subset_univ _, subset_univ _,
      disjoint_left.2 fun x _ hx => by simp [torus.model] at hx,
      fun p v w => NearlySymmetricPlane.planeMetric_mul_I p v w⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I (subset_univ _) _⟩
  meetsEveryRegion := fun x _ => ⟨(0 : ℂ), rfl, by
    simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]⟩
  exists_compact := ⟨∅, isCompact_empty, fun _ _ => mem_univ _⟩
  disjoint_closure := disjoint_left.2 fun x _ hx => by simp [torus, torus.model] at hx

/-- Example: a summand of a class that every generator has is not zero. -/
theorem exists_spincHomology_nontrivial :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
        (J : T.Path) (or : T.Orientations)
        (s : δ.Spinc),
      (∀ x, D.IsGeneratorSpinc x s) ∧ Nontrivial (T.spincHomology J or s) :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram, inferInstance,
    ballFloerData,
    ⟨_, complexStructurePath_mem_paths⟩, ballOrientations, ballSpinc,
    fun x => (isGeneratorSpinc_iff x _).2 rfl,
    (nonempty_spincHomology_equiv ⟨_, complexStructurePath_mem_paths⟩).some.toEquiv.nontrivial⟩

/-- Example: without counted disks the complex on no generators still has no homology, although
there is a generator. -/
theorem exists_homology_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
        (J : T.Path) (or : T.Orientations),
      Nonempty D.Generator ∧ (∀ x y φ, ¬ D.IsCounted x y φ) ∧ Subsingleton (T.homology J or ∅) :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram, inferInstance,
    ballFloerData,
    ⟨_, complexStructurePath_mem_paths⟩, ballOrientations, ⟨ballGenerator⟩, not_isCounted,
    (nonempty_signedHomology_zeroDim (d := ballDiagram.size) rfl ballOrientations
      (complexStructurePath _) ballDiagram.IsCounted ∅).some.toEquiv.subsingleton⟩

/-- Example: a single generator without counted disks gives a line modulo two: the constant
disk is not counted. -/
theorem exists_homologyModTwo_line :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path),
      Subsingleton D.Generator ∧ (∀ x y φ, ¬ D.IsCounted x y φ) ∧
        Module.finrank (ZMod 2) (D.homologyModTwo T J) = 1 :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram,
    inferInstance, ballFloerData, ⟨_, complexStructurePath_mem_paths⟩, inferInstance, not_isCounted,
    finrank_homologyModTwo _⟩

/-- Example: without circles the constant disk at the empty tuple has index zero, so it is not
counted. -/
theorem exists_size_zero_not_isCounted :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface),
      D.size = 0 ∧ Nonempty D.Generator ∧ ∀ x y φ, ¬ D.IsCounted x y φ :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram,
    inferInstance, rfl, ⟨ballGenerator⟩, not_isCounted⟩

/-- Example: for some data an impossible property is not generic. -/
theorem exists_not_holdsForGenericPath :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)),
        ¬ T.HoldsForGenericPath fun _ => False :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram, inferInstance,
    ballFloerData,
    not_holdsForGenericPath_false⟩

/-- Example: without circles the constant path at Sym(j) is a path of nearly symmetric
structures. -/
theorem exists_path_size_zero :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)),
      D.size = 0 ∧ Nonempty T.Path :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram, inferInstance,
    ballFloerData, rfl, ⟨⟨_, complexStructurePath_mem_paths⟩⟩⟩

/-- Example: some sutured manifold has the integers as sutured Floer homology. -/
theorem exists_isSFH_int :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o),
      0 < δ.numAnnuli ∧ δ.IsSFH ℤ :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, Nat.one_pos, isSFH_ball⟩

/-- A path is determined by, and exists for, each family of structures on the unit interval. -/
theorem existsUnique_path_of_nearlySymmetric :
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] (d : ℕ)
      (a b : Fin d → Set S) (T : SurfaceFloerData a b)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      J ∈ nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric T.structures →
        ∃! p : T.Path, EqOn p.1 J (Icc 0 1) :=
  fun _ _ _ _ _ _ _ _ T _ hJ => T.existsUnique_path_eqOn hJ

/-- The plane with one point: a family that leaves Sym(j) after time one has the structures of a
path on the unit interval and is not itself a path. -/
theorem exists_nearlySymmetric_notMem_paths :
    ∃ J ∈ nearlySymmetricPaths SymmetricProductSpace.mk planeFloerData.nearDiagonal
      planeFloerData.metric planeFloerData.structures, J ∉ planeFloerData.paths := by
  have hI := ComplexStructurePath.isNearlySymmetricPathFor_smul_I (S := ℂ) (d := 1)
    (V := planeFloerData.nearDiagonal) (subset_univ _) planeFloerData.metric
  obtain ⟨F, ⟨hdata, -⟩⟩ := planeFloerData.exists_isNearlySymmetric
  let J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1) :=
    fun s x => if s ≤ 1 then complexStructure _ x else 0
  have hJ : EqOn J (fun _ => complexStructure _) (Icc 0 1) := fun s hs =>
    funext fun _ => if_pos hs.2
  refine ⟨J, ⟨hI.congr hJ, fun s hs => ?_⟩, fun h => ?_⟩
  · rw [hJ hs]
    exact ⟨hdata, hI⟩
  · have h2 := h.2 2
    rw [projIcc_of_right_le zero_le_one one_le_two] at h2
    have hne : J 2 ≠ J 1 := fun e => by
      have h := congrFun e (SymmetricProductSpace.mk fun _ => (0 : ℂ))
      simp only [J] at h
      rw [if_neg (by norm_num : ¬ (2 : ℝ) ≤ 1), if_pos le_rfl] at h
      have h1 : (0 : ℂ) = Complex.I * 1 := congrFun (DFunLike.congr_fun h (fun _ => (1 : ℂ))) 0
      exact Complex.I_ne_zero (by simpa using h1.symm)
    exact hne h2

/-- The structures of a path turn tangent vectors as `Sym(j)` does: both are tamed by one form, so
none of them sends a vector to its opposite under `Sym(j)`. -/
theorem path_apply_ne_neg :
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] (d : ℕ)
      (a b : Fin d → Set S) (T : SurfaceFloerData a b) (J : T.Path), ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (x : SymmetricProductSpace S d) (v : Fin d → ℂ), v ≠ 0 →
        (J.1 s x v : Fin d → ℂ) ≠ -(Complex.I • v) := by
  intro S _ _ _ _ d a b T J s hs x v hv h
  obtain ⟨F, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := T.exists_isNearlySymmetric
  by_cases hx : x ∈ T.nearDiagonal
  · have h1 : (Complex.I • v : Fin d → ℂ) = -(Complex.I • v) :=
      (J.2.1.1.2.1 s hs x hx v).symm.trans h
    exact hv ((smul_eq_zero.1 (self_eq_neg.1 h1)).resolve_left Complex.I_ne_zero)
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.isQuotientMap_mk.surjective x
    obtain ⟨B, -, hBI, hB, ⟨-, hJ⟩, -⟩ :=
      FloerAnalysis.Scaling.exists_form hdiag hg J.2.1.1 hs hx
    have h1 := hJ v hv
    have h2 := hB v hv
    have h3 : B (Complex.I • v) (J.1 s (SymmetricProductSpace.mk p) v) = -B v v := by
      refine (congrArg (B (Complex.I • v)) h).trans ?_
      rw [map_neg, hBI]
    linarith

/-- Where the open set is everything, `Sym(j)` is the only structure, and the data have one path. -/
theorem path_eq_of_nearDiagonal_eq_univ :
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] (d : ℕ)
      (a b : Fin d → Set S) (T : SurfaceFloerData a b), T.nearDiagonal = univ →
        ∀ J J' : T.Path, J = J' := by
  intro S _ _ _ _ d a b T hT J J'
  have h : ∀ (K : T.Path) (s : ℝ) (x : SymmetricProductSpace S d) (v : Fin d → ℂ),
      K.1 s x v = Complex.I • v := fun K s x v => by
    rw [K.2.2 s]
    exact K.2.1.1.2.1 _ (projIcc 0 1 zero_le_one s).2 x (hT ▸ mem_univ x) v
  exact Subtype.ext (funext fun s => funext fun x => ContinuousLinearMap.ext fun v =>
    (h J s x v).trans (h J' s x v).symm)

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {δ : SuturedManifold o}

/-- Every diagram with a point on its surface has data. -/
theorem nonempty_surfaceFloerData (D : BalancedDiagram δ) [Nonempty D.Surface] :
    Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) :=
  let ⟨T⟩ := D.nonempty_surfaceFloerData
  ⟨T⟩

variable {D : BalancedDiagram δ} [Nonempty D.Surface]
  (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))

/-- For every diagram and data, what holds for a generic path holds for some path, and the paths
at which it holds come arbitrarily close to Sym(j). -/
theorem exists_path_of_holdsForGenericPath {P : T.Path → Prop} (h : T.HoldsForGenericPath P) :
    ∃ p, P p := by
  obtain ⟨U, -, hU, G, -, hG, hP⟩ := h
  obtain ⟨F, ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, -⟩⟩ := T.exists_isNearlySymmetric
  have hI := ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag T.metric
  have : Nonempty ↥(nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      (T.structures ∩ U)) :=
    ⟨⟨fun _ => complexStructure D.SymProduct, hI, fun s _ =>
      ⟨⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, hI⟩, hU⟩⟩⟩
  obtain ⟨J, hJ⟩ := hG.nonempty
  obtain ⟨p, -, hp⟩ := hP J hJ
  exact ⟨p, hp⟩

/-- For every diagram and data, what every path has is generic: the witness path need only agree
with the family on the unit interval. -/
theorem holdsForGenericPath_true : T.HoldsForGenericPath fun _ => True :=
  ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun J _ =>
    have ⟨p, hp, _⟩ := T.existsUnique_path_eqOn (J := J.1) ⟨J.2.1, fun s hs => (J.2.2 s hs).1⟩
    ⟨p, hp, trivial⟩⟩

/-- Only the paths near Sym(j) matter: a generic path stays in any given neighbourhood of it. -/
theorem holdsForGenericPath_mem {N : Set (EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)}
    (hN : IsOpen N) (h : complexStructure D.SymProduct ∈ N) :
    T.HoldsForGenericPath fun J => ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ N :=
  ⟨N, hN, h, univ, IsGδ.univ, dense_univ, fun J _ =>
    have ⟨p, hp, _⟩ := T.existsUnique_path_eqOn (J := J.1) ⟨J.2.1, fun s hs => (J.2.2 s hs).1⟩
    ⟨p, hp, fun s hs => hp hs ▸ (J.2.2 s hs).2⟩⟩

/-- What follows from a generic property is generic. -/
theorem holdsForGenericPath_mono {P Q : T.Path → Prop} (hPQ : ∀ p, P p → Q p)
    (h : T.HoldsForGenericPath P) : T.HoldsForGenericPath Q :=
  let ⟨U, hUo, hU, G, hGd, hG, hP⟩ := h
  ⟨U, hUo, hU, G, hGd, hG, fun J hJ => let ⟨p, e, hp⟩ := hP J hJ; ⟨p, e, hPQ p hp⟩⟩

/-- Where no counted disk joins generators of `G`, the homology on `G` is free on `G`. -/
theorem nonempty_homology_equiv_of_count_eq_zero (J : T.Path) (or : T.Orientations)
    (G : Set D.Generator)
    (h : ∀ x ∈ G, ∀ y ∈ G, or.signedCount J.1 x y (D.IsCounted x y) = 0) :
    Nonempty (T.homology J or G ≃+ (↥G →₀ ℤ)) := by
  have h0 : or.signedDifferential J.1 D.IsCounted G = 0 := Finsupp.lhom_ext fun x a => by
    simp [CoherentOrientation.signedDifferential, h x x.2]
  unfold SurfaceFloerData.homology CoherentOrientation.signedHomology
  rw [h0]
  have hb : (LinearMap.range (0 : (↥G →₀ ℤ) →ₗ[ℤ] (↥G →₀ ℤ))).submoduleOf
      (LinearMap.ker (0 : (↥G →₀ ℤ) →ₗ[ℤ] (↥G →₀ ℤ))) = ⊥ := by
    simp [Submodule.submoduleOf, LinearMap.range_zero]
  exact ⟨((Submodule.quotEquivOfEqBot _ hb).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).toAddEquiv⟩

/-- A class that no generator has contributes nothing. -/
theorem subsingleton_spincHomology_of_forall_not (J : T.Path) (or : T.Orientations) (s : δ.Spinc)
    (h : ∀ x, ¬ D.IsGeneratorSpinc x s) : Subsingleton (T.spincHomology J or s) := by
  obtain ⟨e⟩ := nonempty_homology_equiv_of_count_eq_zero T J or {x | D.IsGeneratorSpinc x s}
    fun x hx => absurd hx (h x)
  have : IsEmpty ↥{x | D.IsGeneratorSpinc x s} := ⟨fun x => h x.1 x.2⟩
  exact e.toEquiv.subsingleton

/-- The complex modulo two is the integral one reduced modulo two wherever the counted classes
have finitely many disks, all with signs. -/
theorem nonempty_homologyModTwo_equiv_reduction (J : T.Path) (or : T.Orientations)
    (hφ : ∀ x y, {φ : DiskClass x y | D.IsCounted x y φ ∧ (disks J φ).Nonempty}.Finite)
    (hO : ∀ x y (φ : DiskClass x y), D.IsCounted x y φ → (disks J φ).Finite)
    (hs : ∀ x y (φ : DiskClass x y), D.IsCounted x y φ → ∀ O ∈ disks J φ,
      or.diskSign J.1 φ O = 1 ∨ or.diskSign J.1 φ O = -1) :
    Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] differentialHomology (Finsupp.linearCombination
      (ZMod 2) fun x : D.Generator => ∑ᶠ y : D.Generator, Finsupp.single y
        ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2))) := by
  have e : (fun x : D.Generator => ∑ᶠ y : D.Generator, Finsupp.single y
        ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2)) =
      fun x : D.Generator => ∑ᶠ y : D.Generator, Finsupp.single y
        (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          (x : D.SymProduct) y (D.IsCounted x y)) :=
    funext fun x => finsum_congr fun y => congrArg _
      (CoherentOrientation.intCast_signedCount_eq_diskCount or J.1 x y (D.IsCounted x y)
        (fun φ h => (h.1 1).2 rfl) (hφ x y) (hO x y) (hs x y))
  unfold BalancedDiagram.homologyModTwo
  rw [e]
  exact ⟨LinearEquiv.refl _ _⟩

/-- Equivalence of systems of orientations is symmetric and transitive. -/
theorem areEquivalentOrientations_symm_trans {o₁ o₂ o₃ : T.Orientations}
    (h : T.AreEquivalentOrientations o₁ o₂) (h' : T.AreEquivalentOrientations o₂ o₃) :
    T.AreEquivalentOrientations o₂ o₁ ∧ T.AreEquivalentOrientations o₁ o₃ :=
  ⟨fun x φ J r b hJ hr hb => (h x φ J r b hJ hr hb).symm,
    fun x φ J r b hJ hr hb => (h x φ J r b hJ hr hb).trans (h' x φ J r b hJ hr hb)⟩

/-- Changing the orientation of each generator gives an equivalent system with the same homology:
the signs cancel on every class from a generator to itself. -/
theorem areEquivalentOrientations_of_differsAtGenerators {o₁ o₂ : T.Orientations}
    {f : D.Generator → ℤˣ}
    (h : FloerAnalysis.Orientation.DiffersAtGenerators o₁ o₂ f) :
    T.AreEquivalentOrientations o₁ o₂ ∧ ∀ (J : T.Path) (G : Set D.Generator),
      Nonempty (T.homology J o₁ G ≃+ T.homology J o₂ G) :=
  ⟨fun x φ J r b hJ hr hb => by
      rw [h φ J r b hJ hr hb, Int.units_mul_self, Units.val_one, one_mul],
    T.nonempty_homology_equiv_of_differsAtGenerators h⟩

/-- A sutured Floer homology group may be replaced by an isomorphic one. -/
theorem isSFH_congr {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (h : δ.IsSFH A) : δ.IsSFH B := by
  obtain ⟨D', hD, ⟨hS, ⟨i⟩⟩ | ⟨hS, T', or, hg⟩⟩ := h
  · exact ⟨D', hD, Or.inl ⟨hS, ⟨i.trans e⟩⟩⟩
  · exact ⟨D', hD, Or.inr ⟨hS, T', or,
      holdsForGenericPath_mono T' (fun _ hp => hp.map (·.trans e)) hg⟩⟩

/-- On a diagram without generators there is a coherent system, every homology group vanishes,
and, if the diagram is admissible, the zero group is the sutured Floer homology. -/
theorem isSFH_punit_of_isEmpty_generator (D : BalancedDiagram δ) [Nonempty D.Surface]
    (hD : D.IsAdmissible) [hG : IsEmpty D.Generator]
    (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) :
    (∀ (J : T.Path) (or : T.Orientations) (G : Set D.Generator),
      Subsingleton (T.homology J or G)) ∧
      (∀ J : T.Path, Subsingleton (D.homologyModTwo T J)) ∧ δ.IsSFH PUnit := by
  have h0 : ∀ x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)), False :=
    fun x => IsEmpty.false (α := D.Generator) x
  let or₀ : T.Orientations :=
    { sign := fun x _ _ _ _ _ => (h0 x).elim
      sign_eq_one_or := fun x _ _ _ _ _ => (h0 x).elim
      sign_mul_relSign := fun x _ _ _ _ _ _ => (h0 x).elim
      sign_transport := fun x _ _ _ _ _ _ _ => (h0 x).elim
      sign_reframe := fun x _ _ _ _ _ _ => (h0 x).elim
      sign_glue := fun x _ _ _ _ _ _ _ _ _ _ => (h0 x).elim
      sign_sphereSum := fun x _ _ _ _ _ _ _ _ _ _ _ _ => (h0 x).elim }
  have hz : ∀ (J : T.Path) (or : T.Orientations) (G : Set D.Generator),
      Subsingleton (T.homology J or G) := fun J or G => by
    obtain ⟨e⟩ := nonempty_homology_equiv_of_count_eq_zero T J or G fun x _ => (h0 x).elim
    exact e.toEquiv.subsingleton
  refine ⟨hz, fun J => D.subsingleton_homologyModTwo_of_isEmpty T J,
    D, hD, Or.inr ⟨‹_›, T, or₀, ?_⟩⟩
  refine holdsForGenericPath_mono T (fun J _ => ?_) (holdsForGenericPath_true T)
  have := hz J or₀ univ
  exact ⟨{ toFun := fun _ => PUnit.unit, invFun := fun _ => 0,
           left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => rfl,
           map_add' := fun _ _ => rfl }⟩

/-- The circles cross transversally, so a diagram has finitely many generators. -/
theorem finite_generator (D : BalancedDiagram δ) : Finite D.Generator := by
  cases isEmpty_or_nonempty D.Surface with
  | inl h =>
    have : Subsingleton D.SymProduct := ⟨fun a b => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective a
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective b
      rw [Subsingleton.elim p q]⟩
    exact Finite.of_subsingleton
  | inr h =>
    have := D.t2Space_surface
    exact (FloerAnalysis.finite_generators D.isCurveFamily_lower D.isCurveFamily_upper
      D.transverse).to_subtype

/-- A sutured Floer homology group is a finitely generated abelian group. -/
theorem finite_of_isSFH {A : Type} [AddCommGroup A] (h : δ.IsSFH A) : Module.Finite ℤ A := by
  obtain ⟨D', -, ⟨-, ⟨e⟩⟩ | ⟨hS, T', or, hg⟩⟩ := h
  · have := finite_generator D'
    exact Module.Finite.equiv e.toIntLinearEquiv
  · have := finite_generator D'
    obtain ⟨J, ⟨e⟩⟩ := exists_path_of_holdsForGenericPath T' hg
    have : Module.Finite ℤ (T'.homology J or univ) := by
      unfold SurfaceFloerData.homology CoherentOrientation.signedHomology
      infer_instance
    exact Module.Finite.equiv e.toIntLinearEquiv

end

section Shell

open Sutured.Shell

/-- The diagram of the shell with two parallel circles. -/
abbrev parallelDiagram : BalancedDiagram Shell.sutures :=
  Shell.diagram 0 1 (by norm_num)

/-- The diagram of the shell with two crossing circles. -/
abbrev crossedDiagram : BalancedDiagram Shell.sutures :=
  Shell.diagram 1 0 (by norm_num)

/-- Example with one circle of each kind: parallel circles have no generator, data and a path
exist, and the homology is zero, over the integers and modulo two. -/
theorem exists_size_one_homology_zero :
    parallelDiagram.size = 1 ∧ IsEmpty parallelDiagram.Generator ∧
      ∃ T : SurfaceFloerData (Set.range ∘ parallelDiagram.lower)
          (Set.range ∘ parallelDiagram.upper),
        Nonempty T.Path ∧
          (∀ J, Subsingleton (parallelDiagram.homologyModTwo T J)) ∧
          ∀ (J : T.Path) (or : T.Orientations) (G : Set parallelDiagram.Generator),
            Subsingleton (T.homology J or G) := by
  have hd : ∀ s t : Circle, equatorCircle 0 1 s ≠ equatorCircle (-0) (-1) t := fun s t h => by
    have := (equatorCircle_eq_neg h).2
    norm_num at this
  have he : IsEmpty parallelDiagram.Generator :=
    parallelDiagram.isEmpty_generator_of_card_lt Finset.univ ∅
      (by show (∅ : Finset (Fin 1)).card < (Finset.univ : Finset (Fin 1)).card; simp)
      fun i _ j _ => disjoint_left.2 fun w ⟨s, hs⟩ ⟨t, ht⟩ => hd s t (hs.trans ht.symm)
  obtain ⟨T⟩ := nonempty_surfaceFloerData parallelDiagram
  obtain ⟨p, -⟩ := exists_path_of_holdsForGenericPath T (holdsForGenericPath_true T)
  exact ⟨rfl, he, T, ⟨p⟩, fun J => parallelDiagram.subsingleton_homologyModTwo_of_isEmpty T J,
    fun J or G => parallelDiagram.subsingleton_homology_of_isEmpty T J or G⟩

/-- Example: crossing circles give an admissible diagram with exactly two generators that has data
and a path. -/
theorem crossedDiagram_two_generators :
    crossedDiagram.IsAdmissible ∧ Nat.card crossedDiagram.Generator = 2 ∧
      ∃ T : SurfaceFloerData (Set.range ∘ crossedDiagram.lower) (Set.range ∘ crossedDiagram.upper),
        Nonempty T.Path := by
  refine ⟨isAdmissible_crossed, ?_, ?_⟩
  · let w₁ : Equator := ⟨Complex.I, Complex.I_ne_zero⟩
    let w₂ : Equator := ⟨-Complex.I, neg_ne_zero.2 Complex.I_ne_zero⟩
    have hne : w₁ ≠ w₂ := fun h => by
      have := congrArg (fun w : Equator => (w : ℂ).im) h
      simp [w₁, w₂] at this
      norm_num at this
    have key : (torus (Set.range ∘ crossedDiagram.lower) ∩ torus (Set.range ∘ crossedDiagram.upper))
        = {SymmetricProductSpace.mk fun _ => w₁, SymmetricProductSpace.mk fun _ => w₂} := by
      have hmem : ∀ w : Equator, (w ∈ range (equatorCircle 1 0) ∧
          w ∈ range (equatorCircle (-1) (-0))) ↔ w = w₁ ∨ w = w₂ := fun w => by
        have h := Set.ext_iff.1 (circleSet_inter_eq (a := 1) (by norm_num)) w
        have hu : ∀ c : Circle → Equator, Manifold3.circleSet (fun _ : Fin 1 => c) = range c :=
          fun c => iUnion_const _
        change w ∈ Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 1 0) ∩
          Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-1) (-0)) ↔ _ at h
        rw [hu, hu] at h
        exact h.trans (or_congr (Subtype.ext_iff (a1 := w) (a2 := w₁)).symm
          (Subtype.ext_iff (a1 := w) (a2 := w₂)).symm)
      ext x
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, r, hr, he⟩
        obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r q).1 he
        have hqr : q = r := funext fun k => by
          rw [hσ, Function.comp_apply, Subsingleton.elim (α := Fin 1) (σ k) k]
        rcases (hmem (q (0 : Fin 1))).1 ⟨hq (0 : Fin 1), hqr ▸ hr (0 : Fin 1)⟩ with h | h
        · exact Or.inl (congrArg _ (funext fun k => by
            rw [Subsingleton.elim (α := Fin 1) k 0, h]))
        · exact Or.inr (congrArg _ (funext fun k => by
            rw [Subsingleton.elim (α := Fin 1) k 0, h]))
      · rintro (rfl | rfl)
        · exact ⟨⟨_, fun _ => ((hmem w₁).2 (Or.inl rfl)).1, rfl⟩,
            _, fun _ => ((hmem w₁).2 (Or.inl rfl)).2, rfl⟩
        · exact ⟨⟨_, fun _ => ((hmem w₂).2 (Or.inr rfl)).1, rfl⟩,
            _, fun _ => ((hmem w₂).2 (Or.inr rfl)).2, rfl⟩
    refine (Nat.card_coe_set_eq _).trans ((congrArg Set.ncard key).trans (ncard_pair fun h => ?_))
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    exact hne (congrFun hσ (0 : Fin 1)).symm
  · obtain ⟨T⟩ := nonempty_surfaceFloerData crossedDiagram
    obtain ⟨p, -⟩ := exists_path_of_holdsForGenericPath T (holdsForGenericPath_true T)
    exact ⟨T, ⟨p⟩⟩

/-- Example: on a diagram of the shell the class of an inner bigon is counted, although its
multiplicity at a point off the circles is one: only the regions that reach the boundary are
forbidden, and Maslov index one is required. -/
theorem exists_isCounted_bigon :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface) (x y : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : D.SymProduct) y) (p : D.Surface),
      x ≠ y ∧ D.IsAdmissible ∧ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∧
        HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) p φ 1 ∧
        HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) φ 1 ∧
        D.IsCounted x y φ := by
  obtain ⟨hp, x, y, hxy, φ, hn, hμ, h0⟩ := exists_bigonClass (h := by norm_num)
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossedDiagram, inferInstance, x, y, φ, _, hxy, isAdmissible_crossed, hp, hn,
    (hμ 1).2 rfl, hμ, h0⟩

end Shell

section Data

open scoped DirectSum

/-- The notion given back on a closed surface: data of Ozsváth–Szabó with a marked point in every
region and with the closure of the open set off the tori are data here. -/
theorem exists_surfaceFloerData_of_compact :
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      [CompactSpace S] (d : ℕ) (a b : Fin d → Set S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J, IsNearlySymmetric a b B V g J) → MeetsEveryRegion a b B →
      Disjoint (closure V) (torus a ∪ torus b) →
        ∃ T : SurfaceFloerData a b, T.marked = B ∧ T.nearDiagonal = V ∧ T.metric = g :=
  fun _ _ _ _ _ _ _ _ _ B V g hJ hB hV =>
    ⟨⟨B, V, g, hJ, hB, ⟨univ, isCompact_univ, fun _ ⟨_, hk⟩ => (hk (mem_univ _)).elim⟩, hV⟩,
      rfl, rfl, rfl⟩

/-- The closed open set costs nothing: data with only the open set off the tori of compact curves
shrink to data here that keep all their structures. -/
theorem exists_data_shrink :
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] (d : ℕ)
      (a b : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∀ k, IsCompact (a k)) → (∀ k, IsCompact (b k)) → (∃ J, IsNearlySymmetric a b B V g J) →
      MeetsEveryRegion a b B →
      (∃ K : Set S, IsCompact K ∧
        ∀ p : Fin d → S, (∃ k, p k ∉ K) → SymmetricProductSpace.mk p ∈ V) →
        ∃ T : SurfaceFloerData a b, T.marked = B ∧ T.metric = g ∧ T.nearDiagonal ⊆ V ∧
          ∀ J, IsNearlySymmetric a b B V g J → J ∈ T.structures :=
  fun _ _ _ _ _ _ _ _ _ _ _ ha hb hex hB hK =>
    FarFloer.Sutured.exists_data_shrink ha hb hex hB hK

/-- Why the closure of the open set has to miss the tori: where the open set is dense, as it may be
when only it misses them, the complex structure is the only nearly symmetric one. -/
theorem eq_complexStructure_of_dense :
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] (d : ℕ)
      (a b : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
      (J : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      IsNearlySymmetric a b B V g J → Dense V →
        J = complexStructure (SymmetricProductSpace S d) := by
  intro S _ _ _ _ d a b B V g J hJ hd
  obtain ⟨⟨-, -, hV, hdiag, -, -, -⟩, hP⟩ := hJ
  have hI : IsNearlySymmetricPathFor (SymmetricProductSpace.mk : (Fin d → S) → _) V g
      (fun _ => complexStructure (SymmetricProductSpace S d)) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g
  funext x
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) x
  have hc : ∀ {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)},
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g K →
      ContinuousOn (fun y => PathCoefficients.coefficients K x ((0 : ℝ), y)) e.target :=
    fun h => ((FloerAnalysis.mem_smoothPaths_iff.2 ⟨h.1, h.2.1⟩).1 x).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨left_mem_Icc.2 zero_le_one, hy⟩
  have heq : EqOn (fun y => PathCoefficients.coefficients (fun _ => J) x ((0 : ℝ), y))
      (fun y => PathCoefficients.coefficients
        (fun _ => complexStructure (SymmetricProductSpace S d)) x ((0 : ℝ), y))
      (e.target ∩ e.symm ⁻¹' V) := by
    rintro y ⟨-, hy⟩
    have h : J (e.symm y) = complexStructure (SymmetricProductSpace S d) (e.symm y) :=
      ContinuousLinearMap.ext fun v => hP.2.1 0 (left_mem_Icc.2 zero_le_one) _ hy v
    simp only [PathCoefficients.coefficients]
    rw [h]
  have hdense : e.target ⊆ closure (e.target ∩ e.symm ⁻¹' V) := by
    intro y hy
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    have hcont : ContinuousAt e (e.symm y) := continuousAt_extChartAt' (e.map_target hy)
    have hO' : O ∩ e.target ∈ 𝓝 (e (e.symm y)) := by
      rw [e.right_inv hy]
      exact Filter.inter_mem hO ((isOpen_extChartAt_target x).mem_nhds hy)
    obtain ⟨z, ⟨hz, hzs⟩, hzV⟩ := mem_closure_iff_nhds.1 (hd (e.symm y)) _ (Filter.inter_mem
      (hcont.preimage_mem_nhds hO')
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) x).mem_nhds (e.map_target hy)))
    exact ⟨e z, hz.1, hz.2, by show e.symm (e z) ∈ V; rwa [e.left_inv hzs]⟩
  have key := heq.of_subset_closure (hc hP) (hc hI) inter_subset_left hdense
    (mem_extChartAt_target x)
  exact (PathCoefficients.coefficients_self (fun _ => J) 0 x).symm.trans
    (key.trans (PathCoefficients.coefficients_self
      (fun _ => complexStructure (SymmetricProductSpace S d)) 0 x))

/-- With the unit circle as both curves there are marked points inside and outside it: there is
one in every region. -/
theorem exists_marked_inside_and_outside :
    ∀ T : SurfaceFloerData (S := ℂ) (d := 1) (fun _ => Metric.sphere 0 1)
        (fun _ => Metric.sphere 0 1),
      (∃ z ∈ T.marked, ‖z‖ < 1) ∧ ∃ z ∈ T.marked, 1 < ‖z‖ := by
  intro T
  have hset : (⋃ _k : Fin 1, Metric.sphere (0 : ℂ) 1 ∪ Metric.sphere 0 1)ᶜ =
      Metric.ball 0 1 ∪ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    ext z
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have key : ∀ x : ℂ, ‖x‖ ≠ 1 → ∃ z ∈ T.marked, (‖x‖ < 1 → ‖z‖ < 1) ∧ (1 < ‖x‖ → 1 < ‖z‖) := by
    intro x hx
    obtain ⟨z, hz, hzc⟩ := T.meetsEveryRegion x (by simpa using hx)
    refine ⟨z, hz, ?_⟩
    rw [hset] at hzc
    rcases isPreconnected_connectedComponentIn.subset_or_subset
        (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) Metric.isClosed_closedBall.isOpen_compl
        (disjoint_compl_right.mono_left Metric.ball_subset_closedBall)
        (connectedComponentIn_subset _ x) with h | h
    · have hx' := h (mem_connectedComponentIn (x := x) (by
        rcases lt_or_gt_of_ne hx with h' | h' <;> simp [h', h'.le]))
      have hz' := h hzc
      simp only [Metric.mem_ball, dist_zero_right] at hx' hz'
      exact ⟨fun _ => hz', fun h1 => absurd hx' h1.not_gt⟩
    · have hx' := h (mem_connectedComponentIn (x := x) (by
        rcases lt_or_gt_of_ne hx with h' | h' <;> simp [h', h'.le]))
      have hz' := h hzc
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx' hz'
      exact ⟨fun h1 => absurd hx' h1.not_gt, fun _ => hz'⟩
  obtain ⟨z, hz, hz1, -⟩ := key 0 (by simp)
  obtain ⟨w, hw, -, hw1⟩ := key 2 (by simp)
  exact ⟨⟨z, hz, hz1 (by simp)⟩, w, hw, hw1 (by simp)⟩

end Data

section EveryDiagram

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {δ : SuturedManifold o} {D : BalancedDiagram δ} [Nonempty D.Surface]
  (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))

/-- Positivity, for which a point is marked in every region: a class with a disk for a path of the
data has non-negative multiplicities off the circles. -/
theorem domain_nonneg_of_disk (J : T.Path) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    (hφ : (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y φ).Nonempty)
    {f : D.Surface → ℤ} (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    {p : D.Surface} (hp : p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :
    0 ≤ f p :=
  D.domain_nonneg J hφ hf hp

/-- The tori are totally real for every structure of a path: none of their tangent vectors is
sent to another. -/
theorem tori_totally_real (J : T.Path) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : D.SymProduct}
    {v : Fin D.size → ℂ} (hv : v ≠ 0) :
    (x ∈ torus (range ∘ D.lower) → v ∈ tangentVectors (torus (range ∘ D.lower)) x →
      (J.1 s x v : Fin D.size → ℂ) ∉ tangentVectors (torus (range ∘ D.lower)) x) ∧
    (x ∈ torus (range ∘ D.upper) → v ∈ tangentVectors (torus (range ∘ D.upper)) x →
      (J.1 s x v : Fin D.size → ℂ) ∉ tangentVectors (torus (range ∘ D.upper)) x) := by
  obtain ⟨β, -, hpos, hα, hβ⟩ := (T.isTamedPath J.2).2 x
  exact ⟨fun hx hvt h => (hpos s hs v hv).ne' (hα hx v hvt _ h),
    fun hx hvt h => (hpos s hs v hv).ne' (hβ hx v hvt _ h)⟩

/-- The paths form a neighbourhood of Sym(j) among the paths of almost complex structures that are
Sym(j) on the open set: every nearby one agrees on the unit interval with a path of the data. -/
theorem eventually_exists_path :
    Filter.Eventually
      (fun K : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct =>
        ∃ p : T.Path, EqOn p.1 K (Icc 0 1))
      (𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct |
        IsAlmostComplexPath 𝓘(ℝ, Fin D.size → ℂ) K ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.nearDiagonal, ∀ v : Fin D.size → ℂ,
            K s x v = Complex.I • v}] complexStructurePath (d := D.size) D.SymProduct) := by
  obtain ⟨F, ⟨-, -, -, hdiag, -⟩, -⟩ := T.exists_isNearlySymmetric
  have hev := FloerAnalysis.eventually_isNearlySymmetricPathFor_of_isCompact
    (SurfaceFloerData.isCompact_compl_nearDiagonal (T := T)) hdiag
    (g := T.metric) (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag T.metric)
  refine (hev.filter_mono (nhdsWithin_mono _ fun K hK =>
    FloerAnalysis.mem_smoothPaths_iff.2 hK)).mono fun K hK => ?_
  obtain ⟨p, hp, -⟩ := T.existsUnique_path_eqOn
    (SurfaceFloerData.nearlySymmetricPaths_structures.symm.subset hK)
  exact ⟨p, hp⟩

/-- The structures of the data form a neighbourhood of Sym(j) among the almost complex structures
that are Sym(j) on the open set. -/
theorem exists_isOpen_inter_eq_structures :
    ∃ U : Set (EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct),
      IsOpen U ∧ complexStructure D.SymProduct ∈ U ∧
        U ∩ {F | IsAlmostComplexPath 𝓘(ℝ, Fin D.size → ℂ) (fun _ => F) ∧
          ∀ x ∈ T.nearDiagonal, ∀ v : Fin D.size → ℂ, F x v = Complex.I • v} = T.structures :=
  FloerTheory.SuturedPath.exists_isOpen_inter_eq T

/-- The paths of the data are star-shaped about Sym(j): a path scaled towards it is a path. -/
theorem scaledPath_mem (J : T.Path) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    FloerAnalysis.Scaling.scaledPath (fun _ _ => t) J.1 ∈ T.paths :=
  T.scaledPath_mem_paths J.2 ht

/-- On a diagram with circles some path starts at `Sym(j)` and ends elsewhere: scale a structure
that is not `Sym(j)` towards it. -/
theorem exists_path_from_complexStructure (hD : 0 < D.size) : ∃ J : T.Path,
    J.1 0 = complexStructure D.SymProduct ∧ J.1 1 ≠ complexStructure D.SymProduct := by
  obtain ⟨K, hK⟩ : ∃ K : T.Path, K.1 0 ≠ complexStructure D.SymProduct := by
    by_contra! h
    exact FarFloer.Sutured.not_holdsForGenericPath_eq_complexStructure T hD
      (SurfaceFloerData.holdsForGenericPath_of_forall h)
  obtain ⟨F, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := T.exists_isNearlySymmetric
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hK0 : IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric
      fun _ => K.1 0 := (K.2.1.2 0 h0).2
  obtain ⟨J, hJ, -⟩ := T.existsUnique_path_eqOn
    (SurfaceFloerData.nearlySymmetricPaths_structures.symm.subset
      (FloerAnalysis.Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hK0
        (ρ := fun s _ => s) contMDiffOn_fst fun s hs _ => hs))
  refine ⟨J, ?_, fun h => hK ?_⟩
  · rw [hJ h0]
    exact funext fun x => FloerAnalysis.Scaling.scaleToI_zero _
  · rw [← h, hJ (right_mem_Icc.2 zero_le_one)]
    refine funext fun x => Eq.symm (FloerAnalysis.Scaling.scaleToI_one
      (J := FloerAnalysis.Scaling.modelMap (K.1 0 x))
      (ContinuousLinearMap.ext fun v => hK0.1.1 0 h0 x v)
      (FloerAnalysis.Scaling.isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)))
    by_contra hv'
    exact path_apply_ne_neg _ _ _ _ T K 0 h0 x v hv' (eq_neg_of_add_eq_zero_left hv)

/-- Generic properties are closed under conjunction. -/
theorem holdsForGenericPath_and {P Q : T.Path → Prop} (hP : T.HoldsForGenericPath P)
    (hQ : T.HoldsForGenericPath Q) : T.HoldsForGenericPath fun J => P J ∧ Q J :=
  hP.and hQ

/-- A property and its negation are not both generic. -/
theorem not_holdsForGenericPath_and_not (P : T.Path → Prop) :
    ¬ (T.HoldsForGenericPath P ∧ T.HoldsForGenericPath fun J => ¬ P J) := fun h =>
  let ⟨_, hp, hn⟩ := h.1.exists_and h.2
  hn hp

/-- A generic property holds on paths arbitrarily close to Sym(j). -/
theorem exists_near_of_holdsForGenericPath {P : T.Path → Prop} (h : T.HoldsForGenericPath P)
    {N : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)}
    (hN : N ∈ 𝓝 (complexStructurePath (d := D.size) D.SymProduct)) :
    ∃ (J : T.Path) (K : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct),
      EqOn J.1 K (Icc 0 1) ∧ P J ∧ K ∈ N :=
  h.exists_near (Filter.Eventually.filter_mono nhdsWithin_le_nhds hN)

/-- Isomorphic homology for nested generic paths is isomorphic homology for two independently
generic ones, so the order in which paths are chosen does not matter. -/
theorem holdsForGenericPath_nested_iff (T' : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
    (or : T.Orientations) (or' : T'.Orientations) :
    (T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
        Nonempty (T.homology J or univ ≃+ T'.homology J' or' univ)) ↔
      ∃ (P : T.Path → Prop) (P' : T'.Path → Prop), T.HoldsForGenericPath P ∧
        T'.HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' →
          Nonempty (T.homology J or univ ≃+ T'.homology J' or' univ) :=
  FarFloer.Sutured.holdsForGenericPath_homology_nested_iff or or' univ univ

omit T in
/-- The counted classes are those of Maslov index one alone, and the classes from a generator to
itself are periodic: every class has multiplicity zero in the outer regions. -/
theorem isCounted_iff_and_periodic {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    (D.IsCounted x y φ ↔ ∀ μ : ℤ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) φ μ ↔ μ = 1) ∧
    ∀ p ∈ D.outerRegions, ∀ n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) p φ n ↔ n = 0 :=
  ⟨FarFloer.Sutured.isCounted_iff φ, fun _ hp n =>
    FarFloer.Sutured.hasClassMultiplicity_iff_of_mem_outerRegions φ hp n⟩

/-- Every diagram and data have a coherent system, and over every class from a generator to a
generator every path has a framed operator, to which each system gives a sign. -/
theorem nonempty_orientations_and_framed :
    Nonempty T.Orientations ∧
      ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y) (J : T.Path),
        ∃ (r : StripRep D.size D.SymProduct) (b : StripBorder D.size),
          r.IsOver φ ∧ b.IsFraming (r.operator J.1) (stripSections D.size) (stripTargets D.size)
            (stripForms D.size) ∧
          ∀ or : T.Orientations, or.sign φ J.1 r b = 1 ∨ or.sign φ J.1 r b = -1 := by
  obtain ⟨F, hF⟩ := D.exists_framedTori
  refine ⟨T.nonempty_orientations, fun x y φ J => ?_⟩
  obtain ⟨k, R, r, -, hr, -⟩ := FloerAnalysis.Orientation.exists_isOver_static
    (SurfaceFloerData.hasFlatCharts D) hF x.2 y.2 φ 0
  obtain ⟨b, hb⟩ := (T.isTamedPath J.2).exists_framing hF hr
  exact ⟨r, b, hr, hb, fun or => or.sign_eq_one_or φ J.1 r b J.2 hr hb⟩

/-- Two coherent systems differ on every class by one sign, the same for all paths, operators and
framings. -/
theorem existsUnique_sign_ratio (or or' : T.Orientations) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    ∃! ε : ℤˣ, ∀ (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)
      (r : StripRep D.size D.SymProduct) (b : StripBorder D.size), J ∈ T.paths → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
        (stripForms D.size) → or'.sign φ J r b = ε * or.sign φ J r b := by
  obtain ⟨ε, hε⟩ := SurfaceFloerData.exists_hasSignRatio or or' φ
  exact ⟨ε, fun J r b hJ hr hb => hε J r hJ hr b hb, fun ε' hε' =>
    SurfaceFloerData.hasSignRatio_unique (fun J r hJ hr b hb => hε' J r b hJ hr hb) hε⟩

/-- A complete set of paths determines a coherent system: two systems that orient one operator
alike over a class from `x₀` to each generator joined to it, and one over each periodic class at
`x₀`, agree on every class between these generators. -/
theorem sign_eq_of_completePaths (or or' : T.Orientations) {x₀ : D.Generator}
    (hpath : ∀ y : D.Generator, Nonempty (DiskClass x₀ y) →
      ∃ θ : DiskClass x₀ y, AgreeSomewhere or or' θ)
    (hper : ∀ φ : DiskClass x₀ x₀, AgreeSomewhere or or' φ)
    {y z : D.Generator} (hy : Nonempty (DiskClass x₀ y)) (φ : DiskClass y z) (J : T.Path)
    (r : StripRep D.size D.SymProduct) (b : StripBorder D.size) (h : IsFramedOver J φ r b) :
    or.sign φ J.1 r b = or'.sign φ J.1 r b := by
  have one : ∀ {u v : D.Generator} (ψ : DiskClass u v), AgreeSomewhere or or' ψ →
      FloerAnalysis.Orientation.HasSignRatio or or' ψ 1 := by
    rintro u v ψ ⟨J, r, b, ⟨hr, hb⟩, h⟩
    obtain ⟨ε, hε⟩ := SurfaceFloerData.exists_hasSignRatio or or' ψ
    have h' := hε J.1 r J.2 hr b hb
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact hε
    · rcases or.sign_eq_one_or ψ J.1 r b J.2 hr hb with e | e <;> rw [← h, e] at h' <;>
        norm_num at h'
  have h := FurtherTheory.SuturedOrientations.hasSignRatio_one_of_completePaths
    (fun y h => let ⟨θ, hθ⟩ := hpath y h; ⟨θ, one θ hθ⟩) (fun φ => one φ (hper φ)) hy φ J.1 r J.2
    h.1 b h.2
  rw [Units.val_one, one_mul] at h
  exact h.symm

/-- Equivalence of systems is the same as differing by signs of the generators, and equivalent
systems give isomorphic homology for every path and set of generators. -/
theorem areEquivalentOrientations_iff (or or' : T.Orientations) :
    (T.AreEquivalentOrientations or or' ↔
      ∃ f : D.Generator → ℤˣ, FloerAnalysis.Orientation.DiffersAtGenerators or or' f) ∧
    (T.AreEquivalentOrientations or or' → ∀ (J : T.Path) (G : Set D.Generator),
      Nonempty (T.homology J or G ≃+ T.homology J or' G)) :=
  ⟨⟨fun h => h.exists_differsAtGenerators, fun ⟨_, hf⟩ =>
      (areEquivalentOrientations_of_differsAtGenerators T hf).1⟩,
    fun h J G => h.nonempty_homology_equiv J G⟩

/-- The choice of a system within its equivalence class does not change `SFH`. -/
theorem isSFH_of_areEquivalentOrientations (hD : D.IsAdmissible) {or or' : T.Orientations}
    (h : T.AreEquivalentOrientations or or') {A : Type} [AddCommGroup A]
    (hA : T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ A)) :
    (T.HoldsForGenericPath fun J => Nonempty (T.homology J or' univ ≃+ A)) ∧ δ.IsSFH A := by
  refine ⟨holdsForGenericPath_mono T (fun J ⟨e⟩ => ?_) hA,
    D, hD, Or.inr ⟨‹_›, T, or, hA⟩⟩
  obtain ⟨e'⟩ := h.nonempty_homology_equiv J univ
  exact ⟨e'.symm.trans e⟩

/-- At a generic path of an admissible diagram the differential squares to zero, on all generators
and on those of each structure. -/
theorem holdsForGenericPath_differential_comp_self (hD : D.IsAdmissible) (or : T.Orientations) :
    T.HoldsForGenericPath fun J =>
      or.signedDifferential J.1 D.IsCounted univ ∘ₗ or.signedDifferential J.1 D.IsCounted univ = 0 ∧
      ∀ s, or.signedDifferential J.1 D.IsCounted {x | D.IsGeneratorSpinc x s} ∘ₗ
        or.signedDifferential J.1 D.IsCounted {x | D.IsGeneratorSpinc x s} = 0 :=
  FurtherNotions.SuturedPaths.holdsForGenericPath_signedDifferential_comp_self hD or

open CategoryTheory in
/-- Where the differential squares to zero, the homology is that of a short complex. -/
private theorem nonempty_homology_iso (J : T.Path) (or : T.Orientations) (G : Set D.Generator)
    (h : or.signedDifferential J.1 D.IsCounted G ∘ₗ or.signedDifferential J.1 D.IsCounted G = 0) :
    Nonempty (T.homology J or G ≅
      (ShortComplex.moduleCatMk (or.signedDifferential J.1 D.IsCounted G)
        (or.signedDifferential J.1 D.IsCounted G) h).homology) := by
  let S := ShortComplex.moduleCatMk (or.signedDifferential J.1 D.IsCounted G)
    (or.signedDifferential J.1 D.IsCounted G) h
  have e : LinearMap.range S.moduleCatToCycles =
      (LinearMap.range S.f.hom).submoduleOf (LinearMap.ker S.g.hom) :=
    Submodule.ext fun z =>
      ⟨fun ⟨e, he⟩ => ⟨e, congrArg Subtype.val he⟩, fun ⟨e, he⟩ => ⟨e, Subtype.ext he⟩⟩
  exact ⟨(S.moduleCatHomologyIso ≪≫ (Submodule.quotEquivOfEq _ _ e).toModuleIso).symm⟩

open CategoryTheory in
/-- So there the homology is that of a chain complex in Mathlib's sense. -/
theorem holdsForGenericPath_homology_iso (hD : D.IsAdmissible) (or : T.Orientations) :
    T.HoldsForGenericPath fun J => ∃ h, Nonempty (T.homology J or univ ≅
      (ShortComplex.moduleCatMk (or.signedDifferential J.1 D.IsCounted univ)
        (or.signedDifferential J.1 D.IsCounted univ) h).homology) :=
  holdsForGenericPath_mono T (fun J h =>
    ⟨h.1, nonempty_homology_iso T J or univ h.1⟩)
    (holdsForGenericPath_differential_comp_self T hD or)

open CategoryTheory in
/-- So is the summand of each structure. -/
theorem holdsForGenericPath_spincHomology_iso (hD : D.IsAdmissible) (or : T.Orientations) :
    T.HoldsForGenericPath fun J => ∀ s, ∃ h, Nonempty (T.spincHomology J or s ≅
      (ShortComplex.moduleCatMk (or.signedDifferential J.1 D.IsCounted (spincGenerators D s))
        (or.signedDifferential J.1 D.IsCounted (spincGenerators D s)) h).homology) :=
  holdsForGenericPath_mono T (fun J h s =>
    ⟨h.2 s, nonempty_homology_iso T J or _ (h.2 s)⟩)
    (holdsForGenericPath_differential_comp_self T hD or)

/-- There only finitely many disks are counted between two generators, and a coherent system gives
each of them the sign `1` or `-1`. -/
theorem holdsForGenericPath_finite_and_diskSign (hD : D.IsAdmissible) (or : T.Orientations) :
    T.HoldsForGenericPath fun J => ∀ x y : D.Generator,
      Finite (Σ φ : {φ // D.IsCounted x y φ}, disks J φ.1) ∧
      ∀ φ, D.IsCounted x y φ → ∀ O ∈ disks J φ,
        or.diskSign J.1 φ O = 1 ∨ or.diskSign J.1 φ O = -1 :=
  FurtherNotions.SuturedPaths.holdsForGenericPath_finite_and_diskSign hD or

/-- The homology of an admissible diagram does not depend on the generic path: one path has that
of all, and so for each structure. -/
theorem exists_path_forall_homology_equiv (hD : D.IsAdmissible) (or : T.Orientations) :
    ∃ J₀ : T.Path, T.HoldsForGenericPath fun J =>
      Nonempty (T.homology J or univ ≃+ T.homology J₀ or univ) ∧
        ∀ s, Nonempty (T.spincHomology J or s ≃+ T.spincHomology J₀ or s) :=
  FurtherNotions.SuturedPaths.exists_path_homology_equiv hD or

open DirectSum in
/-- The complex is the sum of the subcomplexes of the structures, and so is the homology. -/
theorem nonempty_homology_equiv_directSum (J : T.Path) (or : T.Orientations) :
    Nonempty (T.homology J or univ ≃+
      ⨁ s : {s : δ.Spinc // (fun _ => True) s}, T.spincHomology J or s.1) :=
  FarFloer.Sutured.nonempty_homology_equiv_directSum_spincHomology J or univ _
    fun _ _ _ => iff_of_true trivial trivial

/-- Two generators with a differential from the first to the second that counts `n ≠ 0` disks and
no other: the cycles are the multiples of the second, and the homology is `ℤ/n`. -/
theorem nonempty_homology_equiv_zmod (J : T.Path) (or : T.Orientations) {x y : D.Generator}
    (hxy : x ≠ y) {n : ℤ} (hn : n ≠ 0) (hn' : or.signedCount J.1 x y (D.IsCounted x y) = n)
    (hx : or.signedCount J.1 x x (D.IsCounted x x) = 0)
    (hyx : or.signedCount J.1 y x (D.IsCounted y x) = 0)
    (hy : or.signedCount J.1 y y (D.IsCounted y y) = 0) :
    Nonempty (T.homology J or {x, y} ≃+ ZMod n.natAbs) := by
  classical
  set G : Set D.Generator := {x, y}
  let a : G := ⟨x, Or.inl rfl⟩
  let b : G := ⟨y, Or.inr rfl⟩
  have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  have hG : ∀ z : G, z = a ∨ z = b := fun z =>
    z.2.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  set dd := or.signedDifferential J.1 D.IsCounted G
  have hrow : ∀ z : G, (∑ᶠ w : G, Finsupp.single w (or.signedCount J.1 z.1 w.1
      (D.IsCounted z.1 w.1))) = if z = a then Finsupp.single b n else 0 := by
    intro z
    rw [finsum_eq_finsetSum_of_support_subset _ (s := ({a, b} : Finset G))
      (fun w _ => by rcases hG w with rfl | rfl <;> simp), Finset.sum_pair hab]
    rcases hG z with rfl | rfl
    · simp [a, b, hx, hn']
    · simp [a, b, hyx, hy, hab.symm]
  have hd : ∀ v : G →₀ ℤ, dd v = Finsupp.single b (v a * n) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [hv, hw, add_mul]
    | single z c =>
      simp only [dd, CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, hrow]
      by_cases hz : z = a
      · subst hz; simp
      · simp [hz]
  have hker : ∀ v : G →₀ ℤ, v ∈ LinearMap.ker dd ↔ v a = 0 := fun v => by
    rw [LinearMap.mem_ker, hd, Finsupp.single_eq_zero, mul_eq_zero]
    exact or_iff_left hn
  have hcycle : ∀ v : G →₀ ℤ, v a = 0 → v = Finsupp.single b (v b) := fun v hv => by
    ext z
    rcases hG z with rfl | rfl
    · simp [hv, hab]
    · simp
  let e : ↥(LinearMap.ker dd) →ₗ[ℤ] ZMod n.natAbs :=
    ((Int.castAddHom (ZMod n.natAbs)).toIntLinearMap).comp
      ((Finsupp.lapply b).comp (LinearMap.ker dd).subtype)
  have hsurj : Function.Surjective e := fun c => by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨⟨Finsupp.single b m, (hker _).2 (by simp [hab])⟩, by simp [e]⟩
  have hk : LinearMap.ker e = (LinearMap.range dd).submoduleOf (LinearMap.ker dd) := by
    ext ⟨v, hv⟩
    simp only [e, LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply, LinearMap.mem_range, LinearMap.comp_apply]
    show ((v b : ℤ) : ZMod n.natAbs) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
    refine ⟨fun ⟨m, hm⟩ => ⟨Finsupp.single a m, ?_⟩, fun ⟨w, hw⟩ => ⟨w a, ?_⟩⟩
    · rw [hd, hcycle v ((hker v).1 hv), hm]
      simp [mul_comm]
    · rw [← hw, hd]
      simp [mul_comm]
  exact ⟨((Submodule.quotEquivOfEq _ _ hk.symm).trans
    (e.quotKerEquivOfSurjective hsurj)).toAddEquiv⟩

/-- Two generators with an odd count from the first to the second and no other: the homology modulo
two is zero. -/
theorem subsingleton_homologyModTwo_of_count_eq_one (J : T.Path) {x y : D.Generator} (hxy : x ≠ y)
    (hgen : ∀ z, z = x ∨ z = y)
    (h₁ : diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
      (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y) = 1)
    (h₀ : ∀ z w : D.Generator, ¬(z = x ∧ w = y) → diskCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J.1 (z : D.SymProduct) (w : D.SymProduct)
        (D.IsCounted z w) = 0) :
    Subsingleton (D.homologyModTwo T J) :=
  FarFloer.Sutured.subsingleton_homologyModTwo_of_pair T J hxy hgen fun u v =>
    ⟨fun h => not_not.1 fun hn => zero_ne_one ((h₀ u v hn).symm.trans h),
      fun h => h.1 ▸ h.2 ▸ h₁⟩

/-- Off the points near the diagonal generic paths start nearer to Sym(j) than other structures of
the data are. -/
theorem exists_holdsForGenericPath_dist_lt_of_notMem (hd : 0 < D.size) {x : D.SymProduct}
    (hx : x ∉ closure T.nearDiagonal) : ∃ (v : Fin D.size → ℂ) (r : ℝ),
      (T.HoldsForGenericPath fun J =>
        dist (α := Fin D.size → ℂ) (J.1 0 x v) (Complex.I • v) < r) ∧
      ∃ F ∈ T.structures, r < dist (α := Fin D.size → ℂ) (F x v) (Complex.I • v) := by
  obtain ⟨p, hp⟩ : ∃ p : T.Path, p.1 0 x ≠ complexStructure D.SymProduct x := by
    by_contra! h
    exact FarFloer.Sutured.not_holdsForGenericPath_apply_eq T hd hx
      (holdsForGenericPath_mono T (fun p _ => h p) (holdsForGenericPath_true T))
  obtain ⟨v, hv⟩ : ∃ v : Fin D.size → ℂ, p.1 0 x v ≠ Complex.I • v := DFunLike.ne_iff.1 hp
  have hd : 0 < dist (α := Fin D.size → ℂ) (p.1 0 x v) (Complex.I • v) := dist_pos.2 hv
  have hc : Continuous fun F : EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct =>
      dist (α := Fin D.size → ℂ) (F x v) (Complex.I • v) :=
    Continuous.dist (α := Fin D.size → ℂ) (continuous_fieldValue x v) continuous_const
  exact ⟨v, _, holdsForGenericPath_mono T (fun J hJ => hJ 0 (left_mem_Icc.2 zero_le_one))
      (holdsForGenericPath_mem T (isOpen_Iio.preimage hc)
        (show dist (α := Fin D.size → ℂ) (Complex.I • v) (Complex.I • v) < _ from
          (dist_self _).trans_lt (half_pos hd))), p.1 0,
    p.2.1.2 0 (left_mem_Icc.2 zero_le_one), half_lt_self hd⟩

end EveryDiagram

section Models

/-- Example: on the closed torus with a meridian and a longitude the data have a path that is not
constant. -/
theorem exists_path_not_constant :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (T : SurfaceFloerData a b) (p : T.Path),
      p.1 0 ≠ p.1 1 := by
  have hS : RiemannSurface AngleTorus :=
    { toIsManifold := inferInstance, toT2Space := inferInstance }
  have : Nonempty AngleTorus := ⟨AngleTorus.mk 1 1⟩
  have hdata := TorusShear.isNearlySymmetricData_cornerSet
  have hF : IsNearlySymmetric TorusShear.alphaCurve TorusShear.betaCurve TorusShear.markedPoint
      TorusShear.cornerSet AngleTorus.flatMetric
      (complexStructure (SymmetricProductSpace AngleTorus 1)) :=
    ⟨⟨finite_singleton _, TorusShear.disjoint_markedPoint, hdata⟩,
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdata.2.1 _⟩
  have hcl : Disjoint (closure TorusShear.cornerSet)
      (torus TorusShear.alphaCurve ∪ torus TorusShear.betaCurve) := by
    have hc : ∀ f : AngleTorus → Circle, Continuous f → IsClosed {p : Fin 1 → AngleTorus |
        (f (p 0) : ℂ).re ≤ -1 / 2} := fun f hf =>
      isClosed_le (Complex.continuous_re.comp (continuous_subtype_val.comp
        (hf.comp (continuous_apply 0)))) continuous_const
    refine Disjoint.mono_left (closure_minimal (image_mono ?_)
      (((hc _ AngleTorus.continuous_fst).inter (hc _ AngleTorus.continuous_snd)).isCompact.image
        SymmetricProductSpace.mk.continuous).isClosed) (disjoint_left.2 ?_)
    · exact fun p hp => ⟨hp.1.le, hp.2.le⟩
    · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩ (⟨r, hr, he⟩ | ⟨r, hr, he⟩) <;>
        obtain rfl := TorusModel.mk_injective he
      · have h : (r 0).2 = 1 := hr 0
        rw [mem_ofPred_eq, h] at h2
        norm_num at h2
      · have h : (r 0).1 = 1 := hr 0
        rw [mem_ofPred_eq, h] at h1
        norm_num at h1
  let T : SurfaceFloerData TorusShear.alphaCurve TorusShear.betaCurve :=
    ⟨TorusShear.markedPoint, TorusShear.cornerSet, AngleTorus.flatMetric, ⟨_, hF⟩,
      fun _ hx => TorusShear.marked_mem_connectedComponentIn hx,
      ⟨univ, isCompact_univ, fun _ ⟨_, hk⟩ => (hk (mem_univ _)).elim⟩, hcl⟩
  have hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk TorusShear.cornerSet
      AngleTorus.flatMetric (TorusShear.shearedPath id
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1))) :=
    TorusShear.isNearlySymmetricPathFor_shearedPath contDiff_id
      (fun x hx v => TorusShear.shearGenerator_eq_zero hx v) hdata.2.2.2.2 hF.2
  obtain ⟨p, hp, -⟩ := T.existsUnique_path_eqOn
    ((HoldsForGenericPath.nearlySymmetricPaths_eq_setOf (⟨_, hF⟩ : ∃ J,
      IsNearlySymmetric _ _ _ _ _ J)).symm.subset hJ)
  refine ⟨AngleTorus, inferInstance, inferInstance, hS, inferInstance, 1, _, _, T, p, fun h => ?_⟩
  rw [hp (left_mem_Icc.2 zero_le_one), hp (right_mem_Icc.2 zero_le_one)] at h
  refine TorusShear.shearedPath_ne (τ := id) (J := fun _ => complexStructure _) (s := (1 : ℝ))
    one_ne_zero (fun _ => rfl) fun v => ?_
  rw [← congrFun h TorusShear.crossing]
  show TorusShear.shearAt 0 TorusShear.crossing
    (Complex.I • TorusShear.shearAt (-0) TorusShear.crossing v) = Complex.I • v
  simp [TorusShear.shearAt]

theorem nonempty_stabilised_surface : Nonempty Stabilised.diagram.Surface :=
  ⟨Stabilised.lowerCircle 1⟩

attribute [local instance] nonempty_stabilised_surface

/-- Example: on the crossed diagram of the shell it is not generic to start at Sym(j), so the
neighbourhood in which generic paths are taken cannot be shrunk to a point. -/
theorem exists_not_holdsForGenericPath_eq_complexStructure :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)),
      0 < D.size ∧ ¬ T.HoldsForGenericPath fun J => J.1 0 = complexStructure D.SymProduct := by
  obtain ⟨T⟩ := crossedDiagram.nonempty_surfaceFloerData
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossedDiagram, inferInstance, T, Nat.one_pos,
    FarFloer.Sutured.not_holdsForGenericPath_eq_complexStructure T Nat.one_pos⟩

/-- Example: on the crossed diagram of the shell generic paths start nearer to Sym(j) at some point
than other structures of the data are. -/
theorem exists_holdsForGenericPath_dist_lt :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
      (x : D.SymProduct) (v : Fin D.size → ℂ) (r : ℝ),
      (T.HoldsForGenericPath fun J =>
        dist (α := Fin D.size → ℂ) (J.1 0 x v) (Complex.I • v) < r) ∧
      ∃ F ∈ T.structures, r < dist (α := Fin D.size → ℂ) (F x v) (Complex.I • v) := by
  obtain ⟨T⟩ := crossedDiagram.nonempty_surfaceFloerData
  have hx : SymmetricProductSpace.mk (fun k => crossedDiagram.lower k 1) ∉ closure T.nearDiagonal :=
    fun hx => disjoint_left.1 T.disjoint_closure hx (Or.inl ⟨_, fun k => mem_range_self 1, rfl⟩)
  obtain ⟨v, r, h⟩ := exists_holdsForGenericPath_dist_lt_of_notMem T Nat.one_pos hx
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossedDiagram, inferInstance, T, _, v, r, h⟩

open Stabilised in
/-- The stabilised diagram of the ball has one generator and no counted class: every region
reaches the boundary. -/
theorem stabilised_unique_generator_not_isCounted :
    Nat.card Stabilised.diagram.Generator = 1 ∧
      ∀ x y φ, ¬ Stabilised.diagram.IsCounted x y φ := by
  refine ⟨?_, fun x y φ h => ?_⟩
  · rw [card_generator_of_size_one Stabilised.diagram rfl]
    obtain ⟨p, hp⟩ := exists_inter_eq_singleton
    rw [← image_inter isEmbedding_inclusion.injective] at hp
    exact (Nat.card_coe_set_eq _).trans ((ncard_image_of_injective _
      isEmbedding_inclusion.injective).symm.trans ((congrArg ncard hp).trans (ncard_singleton p)))
  · obtain ⟨f, hf, hcl⟩ := h.exists_isClassDomain
    refine one_ne_zero (FarFloer.Sutured.index_eq_zero_of_domain_eq_zero hcl fun p hp => ?_)
    obtain ⟨φ', -, -, h0⟩ := id hcl
    refine h0 p ⟨hp, ?_⟩
    show (closure (Stabilised.inclusion '' connectedComponentIn
      (Manifold3.circleSet (fun _ : Fin 1 => Stabilised.lowerCircle) ∪
        Manifold3.circleSet (fun _ : Fin 1 => Stabilised.upperCircle))ᶜ p) ∩ _).Nonempty
    have hp' : p ∉ Manifold3.circleSet (fun _ : Fin 1 => Stabilised.lowerCircle) ∪
        Manifold3.circleSet (fun _ : Fin 1 => Stabilised.upperCircle) := hp
    simp only [circleSet_one] at hp' ⊢
    exact Stabilised.component_meets_boundary
      (isClosed_range_circles.1.union isClosed_range_circles.2)
      (fun _ hz => mul_eq_zero_of_mem subset_rfl hz) hp'

/-- Example with one circle of each kind: the stabilised diagram of the ball has data and coherent
systems, for every path and system its homology is `ℤ` and that modulo two a line, and `ℤ` is the
sutured Floer homology of the ball by this diagram too. -/
theorem exists_size_one_homology_int :
    ∃ (D : BalancedDiagram ballSutured) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)),
      D.size = 1 ∧ D.IsAdmissible ∧ Nonempty T.Orientations ∧
        (∀ (J : T.Path) (or : T.Orientations), Nonempty (T.homology J or univ ≃+ ℤ)) ∧
        (∀ J : T.Path, Nontrivial (D.homologyModTwo T J)) ∧
        ∃ or : T.Orientations,
          T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ ℤ) := by
  obtain ⟨hc, hn⟩ := stabilised_unique_generator_not_isCounted
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 hc
  have : Unique Stabilised.diagram.Generator := ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
  obtain ⟨T⟩ := Stabilised.diagram.nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  refine ⟨_, inferInstance, T, rfl, Stabilised.isAdmissible_diagram, ⟨or⟩,
    fun J or => FarFloer.Sutured.nonempty_homology_equiv_int_of_unique hn J or,
    fun J => FarFloer.Sutured.IsIsolatedGenerator.nontrivial_homologyModTwo (x := x)
      (fun y f μ hf _ p hp => ?_) T J,
    or, SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      FarFloer.Sutured.nonempty_homology_equiv_int_of_unique hn J or⟩
  rcases hf with ⟨_, -, -, h0⟩ | ⟨_, -, -, h0⟩ <;>
  · refine h0 p ⟨hp, ?_⟩
    show (closure (Stabilised.inclusion '' connectedComponentIn
      (Manifold3.circleSet (fun _ : Fin 1 => Stabilised.lowerCircle) ∪
        Manifold3.circleSet (fun _ : Fin 1 => Stabilised.upperCircle))ᶜ p) ∩ _).Nonempty
    have hp' : p ∉ Manifold3.circleSet (fun _ : Fin 1 => Stabilised.lowerCircle) ∪
        Manifold3.circleSet (fun _ : Fin 1 => Stabilised.upperCircle) := hp
    simp only [Stabilised.circleSet_one] at hp' ⊢
    exact Stabilised.component_meets_boundary
      (Stabilised.isClosed_range_circles.1.union Stabilised.isClosed_range_circles.2)
      (fun _ hz => Stabilised.mul_eq_zero_of_mem subset_rfl hz) hp'

/-- A class of two generators with a counted bigon enters the differential: some diagram with such
a class has, whenever the count from the first generator to the second is `n ≠ 0` and the others
vanish, homology `ℤ/n`. -/
theorem exists_bigon_differential :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (x y : D.Generator)
      (φ : DiskClass x y) (p : D.Surface),
      x ≠ y ∧ D.IsAdmissible ∧ Nonempty T.Orientations ∧ IsBigonAt p φ ∧ D.IsCounted x y φ ∧
        ∀ (J : T.Path) (or : T.Orientations) (n : ℤ), n ≠ 0 →
          or.signedCount J.1 x y (D.IsCounted x y) = n →
          or.signedCount J.1 x x (D.IsCounted x x) = 0 →
          or.signedCount J.1 y x (D.IsCounted y x) = 0 →
          or.signedCount J.1 y y (D.IsCounted y y) = 0 →
            Nonempty (T.homology J or {x, y} ≃+ ZMod n.natAbs) := by
  obtain ⟨hp, x, y, hxy, φ, hn, hμ, h0⟩ := Shell.exists_bigonClass (h := by norm_num)
  obtain ⟨T⟩ := crossedDiagram.nonempty_surfaceFloerData
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossedDiagram, inferInstance, T, x, y, φ, _, hxy, Shell.isAdmissible_crossed,
    T.nonempty_orientations, ⟨hp, hn, (hμ 1).2 rfl⟩, ⟨hμ, h0⟩,
    fun J or _ hn0 => nonempty_homology_equiv_zmod T J or hxy hn0⟩

/-- Example with two structures: on the solid torus with two longitudinal sutures one summand is
`ℤ` and another, that of a structure of no generator, is zero. -/
theorem exists_spincHomology_int_and_zero :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
        (J : T.Path) (or : T.Orientations) (s s' : δ.Spinc),
      Nonempty D.Generator ∧ (∀ x y φ, ¬ D.IsCounted x y φ) ∧
        Nonempty (T.spincHomology J or s ≃+ ℤ) ∧ Subsingleton (T.spincHomology J or s') := by
  obtain ⟨D, hD, hS⟩ := SolidTorusExample.exists_balancedDiagram_size_zero
  obtain ⟨T⟩ := D.nonempty_surfaceFloerData
  obtain ⟨J, -⟩ := exists_path_of_holdsForGenericPath T (holdsForGenericPath_true T)
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero hD
  obtain ⟨s, hs, huniq⟩ := D.existsUnique_isGeneratorSpinc (default : D.Generator)
  obtain ⟨s', hne⟩ : ∃ s', s' ≠ s := by
    by_contra hh
    push Not at hh
    exact spinc_mk_plainField_ne_wrappedField ((hh _).trans (hh _).symm)
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, D,
    hS, T, J, or, s, s', ⟨default⟩, D.not_isCounted_of_size_eq_zero hD, ?_,
    subsingleton_spincHomology_of_forall_not T J or s' fun x hx =>
      hne (huniq s' (Unique.eq_default x ▸ hx))⟩
  have h : {x : D.Generator | D.IsGeneratorSpinc x s} = univ :=
    eq_univ_of_forall fun x => (Unique.eq_default x).symm ▸ hs
  unfold SurfaceFloerData.spincHomology
  rw [h]
  exact FarFloer.Sutured.nonempty_homology_equiv_int_of_size_eq_zero hD J or

open FloerTheory.SuturedShellCount in
/-- Example with disks: on the crossed diagram of the shell, at the path of Sym(j) that all data
have, each of the two bigons between the two generators is counted and has one disk, their sum is
zero modulo two, and the homology modulo two and that of the one `Spin^c` structure of the two
generators have dimension two. -/
theorem exists_two_disks_homologyModTwo :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (x y : D.Generator) (φ ψ : DiskClass x y) (s : δ.Spinc),
      x ≠ y ∧ φ ≠ ψ ∧ D.IsCounted x y φ ∧ D.IsCounted x y ψ ∧
        (disks J φ).ncard = 1 ∧ (disks J ψ).ncard = 1 ∧
        (∀ z, D.IsGeneratorSpinc z s) ∧
        diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) J.1
          (x : D.SymProduct) y (D.IsCounted x y) = 0 ∧
        Module.finrank (ZMod 2) (D.homologyModTwo T J) = 2 := by
  obtain ⟨T⟩ := crossed.nonempty_surfaceFloerData
  obtain ⟨s, hs⟩ := exists_spinc
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T,
    ⟨_, FloerTheory.SuturedShellCount.complexStructurePath_mem_paths T⟩,
    startGenerator, finishGenerator, bigonClass false, bigonClass true, s, startGenerator_ne,
    bigonClass_ne, isCounted_bigonClass false, isCounted_bigonClass true,
    FloerTheory.SuturedShellCount.ncard_unparametrizedModuli_crossed T _ rfl false,
    FloerTheory.SuturedShellCount.ncard_unparametrizedModuli_crossed T _ rfl true, hs,
    FloerTheory.SuturedShellCount.diskCount_eq_zero T _ rfl _ _,
    FloerTheory.SuturedShellCount.finrank_homologyModTwo T _ rfl⟩

open FloerTheory FloerTheory.SuturedShellCount in
/-- On the crossed diagram of the shell the parity of the multiplicity inside one bigon twists
every system to one that has the same signs over the other bigon and the opposite ones over this. -/
theorem exists_hasSignRatio_bigonClass [Nonempty crossed.Surface]
    {T : SurfaceFloerData (Set.range ∘ crossed.lower) (Set.range ∘ crossed.upper)}
    (or : T.Orientations) : ∃ or' : T.Orientations, ∀ t : Bool,
      FloerAnalysis.Orientation.HasSignRatio (x := startGenerator) (y := finishGenerator) or or'
        (bigonClass t) (if t then 1 else -1) := by
  have : PreconnectedSpace crossed.Surface := Subtype.preconnectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  have hp : centre false ∈ FloerAnalysis.offCurves lowerSet upperSet :=
    shape_mem_offCurves false (by simp)
  have hq : outerPoint ∈ FloerAnalysis.offCurves lowerSet upperSet :=
    mem_offCurves_of_ne abs_cosArg_outerPoint_lt.ne'
  refine ⟨PointTwist.twist crossed.isCurveFamily_lower crossed.isCurveFamily_upper crossed.crosses
    hp hq or, fun t J r hJ hr b hb => ?_⟩
  have h : PointTwist.parity (centre false) outerPoint (bigonClass t) = if t then 1 else -1 := by
    obtain ⟨g, hg, hin, hout⟩ := exists_domain t
    rw [PointTwist.parity_eq hp hq hg, hout _ hq fun ⟨z, hz, hzo⟩ => ?_]
    · cases t
      · rw [hin _ hp (mem_image_of_mem _ (Metric.mem_ball_self one_pos))]
        simp
      · rw [hout _ hp (centre_notMem false)]
        simp
    · have h1 := abs_logRadius_shape_le t (mem_closedBall_zero_iff.1 hz)
      rw [hzo] at h1
      exact absurd h1 (not_le.2 abs_cosArg_outerPoint_lt)
  exact h ▸ rfl

open FloerTheory.SuturedShellCount in
/-- Example: on the crossed diagram of the shell the parity of a multiplicity inside one bigon
twists every system to one that is not equivalent to it, although both are coherent. -/
theorem exists_not_areEquivalentOrientations :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
      (or or' : T.Orientations), ¬ T.AreEquivalentOrientations or or' := by
  obtain ⟨T⟩ := crossed.nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨or', hor⟩ := exists_hasSignRatio_bigonClass or
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T, or, or', fun h => ?_⟩
  obtain ⟨f, hf⟩ := h.exists_differsAtGenerators
  have key : ∀ t : Bool, (if t then 1 else -1) = f startGenerator * f finishGenerator := fun t =>
    SurfaceFloerData.hasSignRatio_unique (hor t) fun J r hJ hr b hb =>
      hf (x := startGenerator) (y := finishGenerator) (bigonClass t) J r b hJ hr hb
  exact absurd ((key false).trans (key true).symm) (by decide)

open FloerTheory.SuturedShellCount in
/-- Example: the number of classes of systems.  On the crossed diagram of the shell, where some two
systems are not equivalent, two among any three are, although the signs that have to agree are also
those at paths that vary with `s`. -/
theorem exists_areEquivalentOrientations_of_three :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (x : D.Generator) (φ : DiskClass x x) (r : StripRep D.size D.SymProduct)
      (b : StripBorder D.size),
      J.1 0 ≠ J.1 1 ∧ IsFramedOver J φ r b ∧ Nonempty T.Orientations ∧
        ∀ o₁ o₂ o₃ : T.Orientations, T.AreEquivalentOrientations o₁ o₂ ∨
          T.AreEquivalentOrientations o₁ o₃ ∨ T.AreEquivalentOrientations o₂ o₃ := by
  obtain ⟨T⟩ := crossed.nonempty_surfaceFloerData
  obtain ⟨J, hJ0, hJ1⟩ := exists_path_from_complexStructure T Nat.one_pos
  obtain ⟨φ, -⟩ := FurtherNotions.ShellGroups.exists_loop
  obtain ⟨r, b, hr, hb, -⟩ := (nonempty_orientations_and_framed T).2 startGenerator startGenerator φ
    J
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T, J, startGenerator, φ, r, b, hJ0 ▸ hJ1.symm, ⟨hr, hb⟩,
    T.nonempty_orientations, fun o₁ o₂ o₃ => ?_⟩
  have key : ∀ or : T.Orientations, T.AreEquivalentOrientations o₁ or ∨
      ∀ x φ P, FloerAnalysis.IsDomain (range ∘ crossed.lower) (range ∘ crossed.upper) φ P →
        FloerAnalysis.Orientation.HasSignRatio (x := x) (y := x) o₁ or φ
          ((-1) ^ P (centre false)) := fun or => by
    obtain ⟨ε, hε⟩ := FurtherNotions.ShellGroups.exists_ratio o₁ or
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine Or.inl fun x φ K q a hK hq ha => ?_
      obtain ⟨P, hP⟩ := FloerAnalysis.exists_isDomain φ
      simpa using (hε x φ P hP K q hK hq a ha).symm
    · exact Or.inr hε
  rcases key o₂ with h₂ | h₂
  · exact Or.inl h₂
  · rcases key o₃ with h₃ | h₃
    · exact Or.inr (Or.inl h₃)
    · refine Or.inr (Or.inr fun x φ K q a hK hq ha => ?_)
      obtain ⟨P, hP⟩ := FloerAnalysis.exists_isDomain φ
      exact (h₂ x φ P hP K q hK hq a ha).trans (h₃ x φ P hP K q hK hq a ha).symm

open FloerTheory.SuturedShellCount in
/-- Example: gluing ties the classes between two generators to the periodic ones.  On the crossed
diagram of the shell some systems agree over one bigon and not over the other, but equivalent
systems never do. -/
theorem exists_sign_eq_of_areEquivalentOrientations :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (x y : D.Generator) (φ ψ : DiskClass x y) (r r' : StripRep D.size D.SymProduct)
      (b b' : StripBorder D.size),
      x ≠ y ∧ IsFramedOver J φ r b ∧ IsFramedOver J ψ r' b' ∧
        (∃ or or' : T.Orientations, or.sign φ J.1 r b = or'.sign φ J.1 r b ∧
          or.sign ψ J.1 r' b' ≠ or'.sign ψ J.1 r' b') ∧
        ∀ or or' : T.Orientations, T.AreEquivalentOrientations or or' →
          or.sign φ J.1 r b = or'.sign φ J.1 r b →
            or.sign ψ J.1 r' b' = or'.sign ψ J.1 r' b' := by
  obtain ⟨T⟩ := crossed.nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨or', h⟩ := exists_hasSignRatio_bigonClass or
  let J : T.Path := ⟨_, FloerTheory.SuturedShellCount.complexStructurePath_mem_paths T⟩
  obtain ⟨r, b, hr, hb, -⟩ := (nonempty_orientations_and_framed T).2 startGenerator finishGenerator
    (bigonClass true) J
  obtain ⟨r', b', hr', hb', hs⟩ := (nonempty_orientations_and_framed T).2 startGenerator
    finishGenerator (bigonClass false) J
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T, J, startGenerator, finishGenerator, bigonClass true,
    bigonClass false, r, r', b, b', startGenerator_ne, ⟨hr, hb⟩, ⟨hr', hb'⟩, ⟨or, or', ?_, ?_⟩, ?_⟩
  · simpa using (h true J.1 r J.2 hr b hb).symm
  · have h' : or'.sign (x := startGenerator) (y := finishGenerator) (bigonClass false) J.1 r' b' =
        -or.sign (x := startGenerator) (y := finishGenerator) (bigonClass false) J.1 r' b' := by
      simpa using h false J.1 r' J.2 hr' b' hb'
    rw [h']
    rcases hs or with e | e <;> rw [e] <;> norm_num
  · intro o₁ o₂ he h₁
    obtain ⟨f, hf⟩ := he.exists_differsAtGenerators
    have e₁ := hf (x := startGenerator) (y := finishGenerator) (bigonClass true) J.1 r b J.2 hr hb
    have e₂ := hf (x := startGenerator) (y := finishGenerator) (bigonClass false) J.1 r' b' J.2 hr'
      hb'
    rcases Int.units_eq_one_or (f startGenerator * f finishGenerator) with e | e
    · rw [e₂, e, Units.val_one, one_mul]
    · rw [← h₁, e] at e₁
      rcases o₁.sign_eq_one_or (x := startGenerator) (y := finishGenerator) (bigonClass true) J.1 r
        b J.2 hr hb with e' | e' <;> rw [e'] at e₁ <;> norm_num at e₁

open FloerTheory.SuturedShellCount in
/-- Example: deforming the path of structures ties the signs at all paths together.  On the crossed
diagram of the shell there are two paths and operators over one class such that two systems that
agree at the first agree at the second, although the sign there depends on the system. -/
theorem exists_sign_eq_of_sign_eq :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J J' : T.Path)
      (x y : D.Generator) (φ : DiskClass x y) (r r' : StripRep D.size D.SymProduct)
      (b b' : StripBorder D.size),
      J ≠ J' ∧ IsFramedOver J φ r b ∧ IsFramedOver J' φ r' b' ∧
        (∃ or or' : T.Orientations, or.sign φ J'.1 r' b' ≠ or'.sign φ J'.1 r' b') ∧
        ∀ or or' : T.Orientations, or.sign φ J.1 r b = or'.sign φ J.1 r b →
          or.sign φ J'.1 r' b' = or'.sign φ J'.1 r' b' := by
  obtain ⟨T⟩ := crossed.nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨or', h⟩ := exists_hasSignRatio_bigonClass or
  obtain ⟨J, J', hJ⟩ : ∃ J J' : T.Path, J ≠ J' := by
    by_contra hall
    push Not at hall
    refine FarFloer.Sutured.not_holdsForGenericPath_eq_complexStructure T Nat.one_pos
      (SurfaceFloerData.holdsForGenericPath_of_forall fun J => ?_)
    rw [hall J ⟨_, FloerTheory.SuturedShellCount.complexStructurePath_mem_paths T⟩]
    rfl
  obtain ⟨r, b, hr, hb, hs⟩ := (nonempty_orientations_and_framed T).2 startGenerator finishGenerator
    (bigonClass false) J
  obtain ⟨r', b', hr', hb', hs'⟩ := (nonempty_orientations_and_framed T).2 startGenerator
    finishGenerator (bigonClass false) J'
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T, J, J', startGenerator, finishGenerator,
    bigonClass false, r, r', b, b', hJ, ⟨hr, hb⟩, ⟨hr', hb'⟩, ⟨or, or', ?_⟩, fun o₁ o₂ h₁ => ?_⟩
  · have h' : or'.sign (x := startGenerator) (y := finishGenerator) (bigonClass false) J'.1 r' b' =
        -or.sign (x := startGenerator) (y := finishGenerator) (bigonClass false) J'.1 r' b' := by
      simpa using h false J'.1 r' J'.2 hr' b' hb'
    rw [h']
    rcases hs' or with e | e <;> rw [e] <;> norm_num
  · obtain ⟨ε, hε, -⟩ := existsUnique_sign_ratio T o₁ o₂ (x := startGenerator)
      (y := finishGenerator) (bigonClass false)
    have e₁ := hε J.1 r b J.2 hr hb
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [hε J'.1 r' b' J'.2 hr' hb', Units.val_one, one_mul]
    · rw [← h₁] at e₁
      rcases hs o₁ with e' | e' <;> rw [e'] at e₁ <;> norm_num at e₁

open FloerTheory.SuturedShellCount in
/-- Example: the systems are coherent also at paths that do not vary with `s`: on the crossed
diagram of the shell such a path gives, for some system, the homology `ℤ/2`. -/
theorem exists_homology_zmod_two_constant_path :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (or : T.Orientations),
      Nonempty D.Generator ∧ J.1 0 = J.1 1 ∧ Nonempty (T.homology J or univ ≃+ ZMod 2) := by
  obtain ⟨T, J, -, or, hJ, -, h⟩ :=
    FloerTheory.SuturedShellSigns.RoundedHomology.exists_homology_crossed
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T, J, or, ⟨startGenerator⟩, hJ, h⟩

/-- The charts of the empty manifold: none. -/
@[reducible] def emptyCharts (H : Type) [TopologicalSpace H] : ChartedSpace H Empty where
  atlas := ∅
  chartAt x := x.elim
  mem_chart_source x := x.elim
  chart_mem_atlas x := x.elim

/-- Example: the empty manifold has `ℤ` as sutured Floer homology, that of its empty diagram, and
not the zero group, although both are finitely generated. -/
theorem exists_isSFH_int_not_punit :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o),
      IsEmpty X ∧ δ.IsSFH ℤ ∧ ¬ δ.IsSFH PUnit.{1} := by
  let c := emptyCharts (EuclideanHalfSpace 3)
  let c' := emptyCharts ℂ
  have hM : IsManifold (𝓡∂ 3) ∞ Empty := { compatible := fun {e} _ he => (notMem_empty e he).elim }
  have hS : RiemannSurface Empty :=
    { toIsManifold := { compatible := fun {e} _ he => (notMem_empty e he).elim }
      toT2Space := inferInstance }
  let or : Manifold.Orientation (𝓡∂ 3) Empty := ⟨fun x => x.elim, fun x => x.elim⟩
  let δ : SuturedManifold or :=
    { numAnnuli := 0
      collar := fun i => i.elim0
      collar_isEmbedding := fun i => i.elim0
      collar_subset := fun i => i.elim0
      collar_disjoint := fun i => i.elim0
      tori := ∅
      rPlus := ∅
      rMinus := ∅
      isClosed_tori := isClosed_empty
      isClosed_rPlus := isClosed_empty
      isClosed_rMinus := isClosed_empty
      disjoint_rPlus_rMinus := empty_disjoint _
      disjoint_tori := empty_disjoint _
      disjoint_tori_collar := fun i => i.elim0
      tori_torus := fun x => x.elim
      boundary_eq := Subsingleton.elim _ _
      mem_rPlus_iff := fun i => i.elim0
      mem_rMinus_iff := fun i => i.elim0
      positive := fun i => i.elim0 }
  let D : BalancedDiagram δ :=
    { size := 0
      Surface := Empty
      inclusion := id
      lower := fun i => i.elim0
      upper := fun i => i.elim0
      field := fun q => q.elim
      height := fun q => q.elim
      lowerZero := fun i => i.elim0
      upperZero := fun i => i.elim0
      tori_eq_empty := rfl
      isGradientLike := ⟨fun q => q.elim, fun q => q.elim,
        ⟨fun i => i.elim0, fun i => i.elim0, disjoint_left.2 fun q => q.elim⟩,
        fun q => q.elim, fun i => i.elim0, fun i => i.elim0,
        ⟨fun q => q.elim, fun q => q.elim, fun q => q.elim, fun i => i.elim0⟩,
        fun q => q.elim, fun q => q.elim⟩
      isEmbedding := Topology.IsEmbedding.id
      contMDiff := fun z => z.elim
      injective_mfderiv := fun z => z.elim
      range_inclusion := Subsingleton.elim _ _
      positive := fun z => z.elim
      lower_isSmoothEmbedding := fun i => i.elim0
      upper_isSmoothEmbedding := fun i => i.elim0
      range_lower := fun i => i.elim0
      range_upper := fun i => i.elim0
      transverse := fun i => i.elim0
      lower_reaches := fun p => p.elim
      upper_reaches := fun p => p.elim }
  have hgen : ∀ E : BalancedDiagram δ, Nat.card E.Generator = 1 ∧ IsEmpty E.Surface := fun E => by
    have hE : IsEmpty E.Surface := ⟨fun z => (E.inclusion z).elim⟩
    have h0 : E.size = 0 := by
      by_contra h
      exact (E.lowerZero ⟨0, Nat.pos_of_ne_zero h⟩).elim
    obtain ⟨hu⟩ := E.nonempty_unique_generator_of_size_eq_zero h0
    exact ⟨Nat.card_unique, hE⟩
  have hadm : D.IsAdmissible := fun _ _ _ y => y.elim
  obtain ⟨hD, hDs⟩ := hgen D
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero rfl
  refine ⟨Empty, inferInstance, c, hM, inferInstance, inferInstance, or, δ, inferInstance,
    ⟨D, hadm, Or.inl ⟨hDs, ⟨(Finsupp.uniqueAddEquiv (M := ℤ) (default : D.Generator))⟩⟩⟩, ?_⟩
  rintro ⟨E, -, ⟨-, ⟨e⟩⟩ | ⟨hne, -⟩⟩
  · obtain ⟨x⟩ : Nonempty E.Generator := (Nat.card_pos_iff.1 ((hgen E).1 ▸ one_pos)).1
    have := e.injective (Subsingleton.elim (e (Finsupp.single x 1)) (e 0))
    simp at this
  · exact (hgen E).2.false hne.some

open FloerTheory.SuturedShellCount in
/-- Example with a differential that is not zero: on the crossed diagram of the shell two systems
of orientations give at one path the homology `ℤ ⊕ ℤ`, where the two bigons cancel, and `ℤ/2`,
where they count with the same sign and the signed count from one generator to the other is not
zero. -/
theorem exists_homology_crossed :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (or or' : T.Orientations),
      D.size = 1 ∧ Nat.card D.Generator = 2 ∧ D.IsAdmissible ∧
        Nonempty (T.homology J or univ ≃+ ℤ × ℤ) ∧ Nonempty (T.homology J or' univ ≃+ ZMod 2) ∧
        ∃ x y, or'.signedCount J.1 x y (D.IsCounted x y) ≠ 0 := by
  obtain ⟨T, J, or, or', -, h, h'⟩ :=
    FloerTheory.SuturedShellSigns.RoundedHomology.exists_homology_crossed
  have hfin : Finite crossed.Generator :=
    Nat.finite_of_card_ne_zero (by rw [natCard_generator]; simp)
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T, J, or, or', rfl, natCard_generator,
    Shell.isAdmissible_crossed, h, h', ?_⟩
  by_contra hzero
  push Not at hzero
  obtain ⟨e⟩ := h'
  obtain ⟨e'⟩ := nonempty_homology_equiv_of_count_eq_zero T J or' univ fun x _ y _ => hzero x y
  have h2 : ∀ v : ↥(univ : Set crossed.Generator) →₀ ℤ, 2 • v = 0 := fun v => by
    refine (e'.symm.trans e).injective ?_
    rw [map_nsmul, map_zero, two_nsmul]
    exact CharTwo.add_self_eq_zero (R := ZMod 2) _
  simpa using congrArg (fun w => w ⟨startGenerator, trivial⟩)
    (h2 (Finsupp.single ⟨startGenerator, trivial⟩ 1))

open FloerTheory.SuturedShellCount in
/-- The direction of the differential: on the crossed diagram of the shell a bigon from `-i` to
`i` has the one Maslov index `1`, and no class from `i` back to `-i` or from a generator to itself
is counted. -/
theorem exists_counted_one_direction :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface) (x y : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : D.SymProduct) y),
      x ≠ y ∧ (∀ μ : ℤ, HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) φ μ ↔ μ = 1) ∧
        D.IsCounted x y φ ∧ ∀ a b ψ, D.IsCounted a b ψ → a = x ∧ b = y :=
  ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, startGenerator, finishGenerator, bigonClass false,
    startGenerator_ne, hasClassMaslovIndex_bigonClass_iff false, isCounted_bigonClass false,
    fun _ _ _ h => eq_of_isCounted h⟩

open FloerTheory.SuturedShellCount Shell in
/-- The hand of the differential: on the annulus `ℂ ∖ {0}`, with the lower circle
`log |w| = Re w / |w|` and the upper circle `log |w| = -Re w / |w|`, the counted classes run from
`-i` to `i`, and none runs back. -/
theorem exists_isCounted_crossed_iff :
    (∀ k, range (crossed.lower k) = {w : Equator | Real.log ‖(w : ℂ)‖ = (w : ℂ).re / ‖(w : ℂ)‖}) ∧
      (∀ k, range (crossed.upper k) =
        {w : Equator | Real.log ‖(w : ℂ)‖ = -((w : ℂ).re / ‖(w : ℂ)‖)}) ∧
      ∀ x y : crossed.Generator, (∃ φ, crossed.IsCounted x y φ) ↔
        (x : crossed.SymProduct) =
          SymmetricProductSpace.mk (fun _ => ⟨-Complex.I, neg_ne_zero.2 Complex.I_ne_zero⟩) ∧
        (y : crossed.SymProduct) =
          SymmetricProductSpace.mk fun _ => ⟨Complex.I, Complex.I_ne_zero⟩ := by
  refine ⟨fun _ => Set.ext fun w => mem_range_equatorCircle.trans ?_,
    fun _ => Set.ext fun w => mem_range_equatorCircle.trans ?_, fun x y => ⟨?_, ?_⟩⟩
  · rw [one_mul, add_zero]
    rfl
  · rw [neg_one_mul, neg_zero, add_zero]
    rfl
  · rintro ⟨φ, h⟩
    obtain ⟨rfl, rfl⟩ := eq_of_isCounted h
    exact ⟨point_start, point_finish⟩
  · rintro ⟨hx, hy⟩
    obtain rfl : x = startGenerator := Subtype.ext (hx.trans point_start.symm)
    obtain rfl : y = finishGenerator := Subtype.ext (hy.trans point_finish.symm)
    exact ⟨_, isCounted_bigonClass false⟩

/-- The differential modulo two is not zero: on an annulus with four crossings two generators are
joined by one counted disk, and there the homology modulo two is smaller than the complex. -/
theorem exists_finrank_homologyModTwo_lt :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path),
      (∃ x y : D.Generator, diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) J.1 (x : D.SymProduct) y (D.IsCounted x y) = 1) ∧
        Module.finrank (ZMod 2) (D.homologyModTwo T J) < Nat.card D.Generator := by
  obtain ⟨T, J, h, hlt⟩ := FloerTheory.SuturedOddCount.exists_finrank_homologyModTwo_lt
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, FloerTheory.SuturedOddCount.diagram, inferInstance, T, J, ⟨_, _, h⟩, hlt⟩

end Models

/-! ### Diagrams of closed manifolds -/

section Closed

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {δ : SuturedManifold o} {D : BalancedDiagram δ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- A property holds for a generic path exactly when, for some neighbourhood `U` of `Sym(j)`, a
generic one of all nearly symmetric paths has it as soon as it is contained in `U`. -/
theorem holdsForGenericPath_iff {P : T.Path → Prop} :
    T.HoldsForGenericPath P ↔
      ∃ U : TopologicalSpace.OpenNhdsOf (complexStructure D.SymProduct),
        HeegaardFloer.HoldsForGenericPath T.exists_isNearlySymmetric fun J =>
          (∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U) → ∃ p : T.Path, EqOn p.1 J (Icc 0 1) ∧ P p := by
  have h (U : Set (EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)) (hU : IsOpen U)
      (Q : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct → Prop) :
      HeegaardFloer.HoldsForGenericPath.model SymmetricProductSpace.mk T.nearDiagonal T.metric
          (T.structures ∩ U) Q ↔
        HeegaardFloer.HoldsForGenericPath T.exists_isNearlySymmetric fun J =>
          (∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U) → Q J := by
    refine Iff.trans (iff_of_eq (GenericPathSanity.holdsForGenericPath_model_congr
      (GenericPathSanity.nearlySymmetricPaths_congr ?_)))
      ((GenericPathSanity.holdsForGenericPath_iff_imp hU).trans
        GenericPathSanity.holdsForGenericPath_iff_model_univ.symm)
    exact fun F hF => ⟨fun h => h.2, fun h => ⟨⟨T.exists_isNearlySymmetric.choose_spec.1, hF⟩, h⟩⟩
  exact ⟨fun ⟨U, hU, hj, hP⟩ => ⟨⟨⟨U, hU⟩, hj⟩, (h U hU _).1 hP⟩,
    fun ⟨U, hP⟩ => ⟨U, U.isOpen, U.mem, (h U U.isOpen _).2 hP⟩⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o' : Manifold.Orientation (𝓡 3) Y} {H : AnalyticDiagram o'}
  {e : OpenPartialHomeomorph D.Surface H.Surface} {G : D.SymProduct → H.SymProduct}

/-- **A closed manifold without a ball.**  When the diagram lies in that of a closed manifold, off the
basepoint and with the same circles, its generic paths are those of the closed one. -/
theorem holdsForGenericPath_iff_closed (h : SharedLemmasB.IsFilledBy T H e G) {P : T.Path → Prop} :
    T.HoldsForGenericPath P ↔
      H.HoldsForGenericPath fun J' => ∃ J : T.Path, SharedLemmasB.CarriesPath G J.1 J' ∧ P J :=
  h.holdsForGenericPath_iff

/-- Every disk of the diagram has, with the system `or` of orientations, the sign that its image has in
the closed manifold with the system `or'`. -/
def HasSignsOfImages (G : D.SymProduct → H.SymProduct) (or : T.Orientations)
    (or' : H.Orientations) : Prop :=
  ∀ (J : T.Path) (J' : H.StructurePath),
    IsNearlySymmetricPathFor SymmetricProductSpace.mk H.nearDiagonal H.metric J' →
    SharedLemmasB.CarriesPath G J.1 J' → ∀ (x y : D.Generator) (x' y' : H.Generator)
      (φ : DiskClass x y)
      (φ' : WhitneyClass (torus (range ∘ H.lower)) (torus (range ∘ H.upper)) x'.1 y'.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) J.1 _ _ _ _ φ,
      ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin (H.genus + 1 - 1) → ℂ) J' _ _ _ _ φ',
        (∀ z, u' z = G (u z)) → or.diskSign J.1 φ {v | IsTranslate u v} =
          CoherentOrientation.diskSign or' J' φ' {v | IsTranslate u' v}

/-- When the diagram lies in that of a closed manifold, the systems of orientations of the closed one
restrict to it: disks have the signs of their images, and equivalent systems restrict to equivalent
ones. -/
theorem exists_restriction_closed (h : SharedLemmasB.IsFilledBy T H e G) :
    ∃ res : H.Orientations → T.Orientations, (∀ or, HasSignsOfImages G (res or) or) ∧
      ∀ or or' : H.Orientations, H.AreEquivalent or or' univ →
        T.AreEquivalentOrientations (res or) (res or') :=
  h.exists_restriction

end Closed

section Ball

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Example: the diagram of the ball lies in that of the 3-sphere without circles, as the sphere
without the basepoint. -/
theorem exists_isFilledBy_ball :
    ∃ (e : OpenPartialHomeomorph ballDiagram.Surface SphereDiagram.analyticDiagram.Surface)
      (G : ballDiagram.SymProduct → SphereDiagram.analyticDiagram.SymProduct),
      SharedLemmasB.IsFilledBy ballFloerData SphereDiagram.analyticDiagram e G := by
  have hs : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  have h0 : ∀ x : ballDiagram.SymProduct, SymmetricProductSpace.points x = 0 := fun x =>
    Multiset.card_eq_zero.1 x.2
  have h0' : ∀ x : SphereDiagram.analyticDiagram.SymProduct,
      SymmetricProductSpace.points x = 0 := fun x => Multiset.card_eq_zero.1 x.2
  refine ⟨chartInfty.symm, fun _ => SymmetricProductSpace.mk fun k => k.elim0,
    ⟨⟨chartInfty_target, ?_, ?_, fun x => ?_, ?_, fun x _ p hp => ?_⟩, ?_, ?_, ?_⟩⟩
  · exact mdifferentiableOn_atlas_symm chartInfty_mem_atlas
  · exact mdifferentiableOn_atlas chartInfty_mem_atlas
  · rw [h0, h0']
    rfl
  · exact Set.ext fun y => ⟨fun _ h => h, fun _ => ⟨emptyTuple, id, hs.elim _ _⟩⟩
  · rw [h0] at hp
    exact absurd hp (Multiset.notMem_zero p)
  any_goals exact Set.ext fun y => ⟨fun _ => ⟨fun k => k.elim0, fun k => k.elim0, hs.elim _ _⟩,
    fun _ => ⟨emptyTuple, ⟨fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _⟩, hs.elim _ _⟩⟩
  · show ((0 : ℂ) : OnePoint ℂ) ∉ chartInfty.source
    rw [chartInfty_source]
    simp

end Ball

end

end Sutured.Test

import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Unique
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.Homotopy
import Canon.Lemmas.Sutured.GenericPaths
import Canon.Models.FurtherNotions.ShellClasses
import Canon.Models.FurtherNotions.ShellDifference
import Canon.Sutured.Floer.OrientationDifference

/-!
# Tests for the difference of two systems of orientations of a sutured diagram

* A map turns a definite number of times along the trajectory through a point off the circles, and
  it is dual to the class of disks with these multiplicities.
* The maps dual to a class of disks are one homotopy class, a product is dual to the juxtaposition,
  and every class from a generator to itself has a dual map.  On a connected surface with two or
  more circles in each family every map is dual to a class from a given generator to itself.
* A homomorphism to the signs has one value on a homotopy class.
* Systems have trivial difference exactly when they are equivalent, differences multiply, and every
  family of homomorphisms is the difference of some system from a given one.
* On a connected surface with two or more circles in each family the difference is unique for each
  `Spin^c` structure of a generator, and it exists when disks join the generators of one structure.
* The parity of the turns through a point is the difference of a system and its twist by the parity
  of the multiplicity at the point.
* On the shell `S² × I` the systems with the groups `ℤ ⊕ ℤ` and `ℤ/2` have a non-trivial difference,
  and there are two classes of systems.
-/

namespace FurtherNotions.OrientationDifferenceTests

open scoped Manifold ContDiff
open Set Sutured Manifold3 HeegaardFloer FloerAnalysis FurtherNotions.SuturedTransfer
open SurfaceFloerData (IsDifference)

/-- The signs of a homomorphism are signs of homotopy classes: homotopic maps differ by a square. -/
theorem apply_eq_of_homotopic {X : Type*} [TopologicalSpace X] (f : C(X, Circle) →* ℤˣ)
    {θ θ' : C(X, Circle)} (h : θ.Homotopic θ') : f θ = f θ' := by
  obtain ⟨H⟩ := h
  let K : C(unitInterval × X, Circle) := ⟨fun p => H p / θ p.2, by fun_prop⟩
  have h0 : ∀ x, K (0, x) = Circle.exp ((0 : C(X, ℝ)) x) := fun x => by simp [K]
  let L := Circle.isCoveringMap_exp.liftHomotopy K 0 h0
  let ζ : C(X, Circle) := ⟨fun x => Circle.exp (L (1, x) / 2), by fun_prop⟩
  have hζ : θ' = θ * (ζ * ζ) := by
    ext1 x
    have h1 : Circle.exp (L (1, x)) = θ' x / θ x := by
      rw [← H.apply_one x]
      exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K 0 h0) (1, x)
    show θ' x = θ x * (Circle.exp (L (1, x) / 2) * Circle.exp (L (1, x) / 2))
    rw [← Circle.exp_add, add_halves, h1, mul_div_cancel]
  rw [hζ, map_mul, map_mul, Int.units_mul_self, mul_one]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- The map `θ` turns `n` times along a trajectory from `R₋` to `R₊` through the point `p`. -/
def Turns (D : BalancedDiagram γ) (p : D.Surface) (θ : C(OnePoint ((𝓡∂ 3).interior M), Circle))
    (n : ℤ) : Prop :=
  ∃ (c : ℝ → M) (a b : ℝ) (f : ℝ → ℝ), IsMIntegralCurveOn c D.field (Icc a b) ∧ c a ∈ γ.rMinus ∧
    c b ∈ γ.rPlus ∧ D.inclusion p ∈ c '' Icc a b ∧ ContinuousOn f (Icc a b) ∧
    (∀ t ∈ Icc a b, ∀ q : (𝓡∂ 3).interior M, c t = q → θ q = Circle.exp (2 * Real.pi * f t)) ∧
    f b - f a = n

/-- The numbers of turns are the domain of the map. -/
theorem turns_iff {p : D.Surface} (hp : p ∉ circleSet D.lower ∪ circleSet D.upper)
    {θ : C(OnePoint ((𝓡∂ 3).interior M), Circle)} {P : D.Surface → ℤ} (hP : IsMapDomain D θ P)
    {n : ℤ} : Turns D p θ n ↔ n = P p := by
  have h := isMapDomain_iff_forall_curve.1 hP
  constructor
  · rintro ⟨c, a, b, f, hc, ha, hb, hpc, hf, hθ, hn⟩
    exact_mod_cast hn.symm.trans (h c a b f p hc ha hb hf hθ hpc)
  · rintro rfl
    obtain ⟨η, -, hη, -⟩ := hP
    obtain ⟨c, a, b, hab, hc, ha, hb, hpc⟩ := exists_curve hp
    obtain ⟨l, hlθ⟩ : ∃ l : C(ℝ, ℝ), ∀ x, Circle.exp (l x) = η (c (projIcc a b hab x)) :=
      exists_forall_exp_eq ⟨_, η.continuous.comp
        (hc.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun x => (projIcc a b hab x).2)⟩
    obtain ⟨e, he⟩ := Circle.exp_surjective (θ OnePoint.infty)
    have hf : ContinuousOn (fun x => (l x + e) / (2 * Real.pi)) (Icc a b) :=
      ((l.continuous.add continuous_const).div_const _).continuousOn
    have hθ : ∀ t ∈ Icc a b, ∀ q : (𝓡∂ 3).interior M, c t = q →
        θ q = Circle.exp (2 * Real.pi * ((l t + e) / (2 * Real.pi))) := fun t ht q hq => by
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_add, he, hlθ, projIcc_of_mem hab ht, hq, hη,
        div_mul_cancel]
    exact ⟨c, a, b, _, hc, ha, hb, hpc, hf, hθ, h c a b _ p hc ha hb hf hθ hpc⟩

/-- Through each point off the circles there is a trajectory from `R₋` to `R₊`, and each map has one
number of turns along it. -/
theorem existsUnique_turns {p : D.Surface} (hp : p ∉ circleSet D.lower ∪ circleSet D.upper)
    (θ : C(OnePoint ((𝓡∂ 3).interior M), Circle)) : ∃! n, Turns D p θ n := by
  obtain ⟨P, hP⟩ := exists_isMapDomain D θ
  exact ⟨P p, (turns_iff hp hP).2 rfl, fun n hn => (turns_iff hp hP).1 hn⟩

variable [Nonempty D.Surface]
  {x y z : D.Generator} {θ θ' : C(OnePoint ((𝓡∂ 3).interior M), Circle)}
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or or' or'' : T.Orientations}
  {δ δ' : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ}

/-- A map is dual to a class of disks exactly when it turns through every point off the circles as
often as the class covers it. -/
theorem isDual_iff_turns {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    (θ : C(OnePoint ((𝓡∂ 3).interior M), Circle)) :
    D.IsDual φ θ ↔ ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, ∀ n, HasClassMultiplicity
      SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ n → Turns D p θ n := by
  obtain ⟨P, hP⟩ := exists_isDomain φ
  obtain ⟨Q, hQ⟩ := exists_isMapDomain D θ
  refine (isDual_iff hP).trans ⟨fun h p hp n hn => (turns_iff hp h).2 ((hP p hp n).1 hn),
    fun h => isMapDomain_iff_forall_curve.2 fun k r t u p hk hr ht hu hθ hp => ?_⟩
  have hp' := notMem_of_curve hk hr ht hp
  rw [isMapDomain_iff_forall_curve.1 hQ k r t u p hk hr ht hu hθ hp,
    (turns_iff hp' hQ).1 (h p hp' _ ((hP p hp' _).2 rfl))]

/-- The maps dual to a class of disks are one homotopy class. -/
theorem isDual_iff_homotopic
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    (h : D.IsDual φ θ) : D.IsDual φ θ' ↔ θ.Homotopic θ' :=
  SuturedTransfer.isDual_iff_homotopic h

/-- The product of dual maps is dual to the juxtaposition. -/
theorem isDual_juxtapose
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z}
    (h : D.IsDual φ θ) (h' : D.IsDual φ' θ') :
    D.IsDual (x := x) (y := z) (juxtapose φ φ') (θ * θ') := by
  obtain ⟨P, hP⟩ := exists_isDomain φ
  obtain ⟨Q, hQ⟩ := exists_isDomain φ'
  exact (isDual_iff (isDomain_juxtapose x.2 y.2 z.2 hP hQ)).2
    (((isDual_iff hP).1 h).mul ((isDual_iff hQ).1 h'))

/-- Every class of disks from a generator to itself has a dual map. -/
theorem exists_isDual
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x) :
    ∃ θ, D.IsDual φ θ := by
  obtain ⟨P, hP⟩ := exists_isDomain φ
  obtain ⟨θ, hθ⟩ := exists_isMapDomain_of_isPeriodicDomain (isPeriodicDomain_of_loop hP)
  exact ⟨θ, (isDual_iff hP).2 hθ⟩

/-- On a connected surface with two or more circles in each family every map is dual to a class from
a given generator to itself. -/
theorem exists_class_isDual [ConnectedSpace D.Surface] (hd : 2 ≤ D.size) (x : D.Generator)
    (θ : C(OnePoint ((𝓡∂ 3).interior M), Circle)) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x,
      D.IsDual φ θ := by
  obtain ⟨P, hP⟩ := exists_isMapDomain D θ
  obtain ⟨φ, hφ⟩ := exists_loop_of_isPeriodicDomain hd x hP.isPeriodicDomain
  exact ⟨φ, (isDual_iff hφ).2 hP⟩

/-- Systems have trivial difference exactly when they are equivalent. -/
theorem isDifference_one_iff : IsDifference or or' 1 ↔ T.AreEquivalentOrientations or or' :=
  SuturedTransfer.isDifference_one_iff

/-- Differences multiply. -/
theorem isDifference_mul (h : IsDifference or or' δ) (h' : IsDifference or' or'' δ') :
    IsDifference or or'' (δ * δ') :=
  SuturedTransfer.isDifference_mul h h'

/-- Every family of homomorphisms is the difference of some system from a given one. -/
theorem exists_isDifference (or : T.Orientations)
    (δ : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ) : ∃ or', IsDifference or or' δ :=
  SuturedTransfer.exists_isDifference or δ

/-- On a connected surface with two or more circles in each family the difference is unique for the
structures of the generators. -/
theorem isDifference_iff_eq [ConnectedSpace D.Surface] (hd : 2 ≤ D.size)
    (h : IsDifference or or' δ) :
    IsDifference or or' δ' ↔ ∀ x s, D.IsGeneratorSpinc x s → δ s = δ' s :=
  ⟨fun h' x _ hs => isDifference_unique h h' hs fun _ hP => exists_loop_of_isPeriodicDomain hd x hP,
    fun he x s hs => he x s hs ▸ h x s hs⟩

/-- Two systems of a diagram with connected surface, two or more circles in each family and classes
of disks between the generators of one structure have a difference. -/
theorem exists_isDifference_of_joined [ConnectedSpace D.Surface] (hd : 2 ≤ D.size)
    (hjoin : ∀ (x y : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s → D.IsGeneratorSpinc y s →
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y)) (or or' : T.Orientations) : ∃ δ, IsDifference or or' δ :=
  SuturedTransfer.exists_isDifference_of_joined (by omega)
    (fun x _ hP => exists_loop_of_isPeriodicDomain hd x hP) hjoin or or'

/-- **Values.**  The parity of the multiplicity at a point twists a system to one whose difference
is the parity of the number of turns along the trajectory through this point. -/
theorem exists_isDifference_turns (or : T.Orientations) {p : D.Surface}
    (hp : p ∉ circleSet D.lower ∪ circleSet D.upper) :
    ∃ (or' : T.Orientations) (δ : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ),
      IsDifference or or' δ ∧ (∀ s θ n, Turns D p θ n → δ s θ = (-1) ^ n) ∧
        ∀ (x : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) x) (n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) p φ n →
          ∀ J ∈ T.paths, ∀ (r : StripRep D.size D.SymProduct) (b : StripBorder D.size), r.IsOver φ →
            b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
              (stripForms D.size) →
              or'.sign φ J r b = ((-1) ^ n : ℤˣ) * or.sign φ J r b := by
  obtain ⟨w, hw⟩ := exists_pointSign hp
  obtain ⟨or', h⟩ := exists_isDifference or fun _ => w
  refine ⟨or', _, h, fun s θ n hn => ?_, fun x φ n hn J hJ r b hr hb => ?_⟩
  · obtain ⟨P, hP⟩ := exists_isMapDomain D θ
    rw [(turns_iff hp hP).1 hn, hw θ P hP]
  · obtain ⟨Q, hQ⟩ := exists_isDomain φ
    obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
    obtain ⟨θ, hθ⟩ := exists_isDual φ
    rw [(hQ p hp n).1 hn, ← hw θ Q ((isDual_iff hQ).1 hθ)]
    exact h x s hs φ θ hθ J hJ r b hr hb

/-- **An example**: on a diagram of the shell with two crossing circles two systems, with the groups
`ℤ ⊕ ℤ` and `ℤ/2` at generic paths, have a difference that is `-1` on some map at the structure of a
generator.  The trivial one is not their difference. -/
theorem exists_isDifference_eq_neg_one :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (_ : Nonempty D.Surface) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
      (or or' : T.Orientations) (δ : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior X), Circle) →* ℤˣ),
        IsDifference or or' δ ∧ ¬ IsDifference or or' 1 ∧
        (∃ (x : D.Generator) (s : γ.Spinc) (θ : _), D.IsGeneratorSpinc x s ∧ δ s θ = -1) ∧
        (T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ ℤ × ℤ)) ∧
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or' univ ≃+ ZMod 2) := by
  obtain ⟨T, J, or, or', δ, h, -, hJ, hJ', ⟨e⟩, ⟨e'⟩⟩ := ShellGroups.exists_difference
  have hne : ¬ IsDifference or or' 1 := fun h1 => by
    obtain ⟨a⟩ := (isDifference_one_iff.1 h1).nonempty_homology_equiv J univ
    have : Finite (ℤ × ℤ) := Finite.of_injective _ ((e.symm.trans a).trans e').injective
    exact not_finite (ℤ × ℤ)
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _,
    inferInstance, T, or, or', δ, h, hne, ?_, hJ.mono fun _ h => ⟨h.1.some.trans e⟩,
    hJ'.mono fun _ h => ⟨h.1.some.trans e'⟩⟩
  by_contra hno
  push Not at hno
  exact hne fun x s hs φ θ hθ J hJ r b hr hb => by
    rw [h x s hs φ θ hθ J hJ r b hr hb, (Int.units_eq_one_or _).resolve_right (hno x s θ hs)]
    rfl

open Sutured.Shell FloerTheory.SuturedShellCount in
/-- **An example**: the shell `S² × I` has `H¹(M, ∂M) = ℤ`, and on its crossed diagram there are two
classes of systems.  Two systems have trivial difference or a fixed other one, and not both. -/
theorem exists_forall_xor_shell :
    ∃ δ : sutures.Spinc → C(OnePoint ((𝓡∂ 3).interior Shell), Circle) →* ℤˣ,
      ∀ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper))
        (or or' : T.Orientations), Xor (IsDifference or or' 1) (IsDifference or or' δ) :=
  ShellGroups.exists_forall_xor

end FurtherNotions.OrientationDifferenceTests

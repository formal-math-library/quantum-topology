import Canon.Topology.StableSpace
import Canon.Lemmas.Topology.FormalSuspensionCohomology
import Canon.Lemmas.Topology.FormalSuspensionCategory
import Canon.Lemmas.Topology.FiniteSpectrumExamples
import Canon.Lemmas.CWComplex.SemilocallySimplyConnected
import Canon.Lemmas.CWComplex.FiniteDiscrete
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented
import Canon.Lemmas.Topology.StableCofibreExact
import Canon.Lemmas.Topology.StableHomotopyClasses

/-!
# Tests for formal suspensions of pointed spaces

The tests show the following.

* Stable homotopy equivalence is an equivalence relation which contains the homotopy
  equivalences of pointed spaces, identifies `(Σ X, n)` with `(X, n + 1)`, and is the relation
  "homotopy equivalent after `k + a` and `k + b` suspensions for some integer `k`", which is
  isomorphism for the stable maps `colim_k [Σ^(k + a) X, Σ^(k + b) Y]` of the Spanier–Whitehead
  category.
* Formal suspension adds to the degree and moves the reduced cohomology up.
* The reduced cohomology of `(X, n)` in degree `i` is the cohomology of `X` relative to its
  base point in degree `i - n`; for well-pointed spaces it is invariant under stable homotopy
  equivalence.
* The sphere spectrum `(S⁰, 0)` and its formal suspensions `(S⁰, n)`: the reduced cohomology of
  `(S⁰, n)` is the coefficient module in degree `n` and zero in the other degrees, the `k`-sphere
  `Σ^k S⁰` desuspended `k` times is the sphere spectrum, `(S⁰, n)` and `(S⁰, m)` are stably
  homotopy equivalent only for `n = m`, and the sphere spectrum is not stably a point.
* The formal suspensions are the objects of a category whose morphisms `(X, a) ⟶ (Y, b)` are
  the stable maps `colim_k [Σ^(a + k) X, Σ^(b + k) Y]`: pointed maps `Σ^p X ⟶ Σ^q Y` with
  `a - p = b - q` represent them, at all late stages `k = p - a = q - b`; a map and its
  suspension represent the same stable map; two maps represent the same stable map exactly when
  they are homotopic after finitely many suspensions; and composition is taken at a common
  stage.  Stable homotopy equivalence is isomorphism in it, `(Σ X, n)` is isomorphic to
  `(X, n + 1)`, and the identity of the sphere spectrum is not the zero stable map.
* The Spanier–Whitehead category `Topology.FiniteSpectrum` is the full subcategory on the
  formal suspensions of finite CW complexes: the sphere spectra `(S⁰, n)` are objects and are
  isomorphic only for equal `n`, the spheres `Sⁿ = (ℝⁿ)⁺` give objects, the pairs of the
  discrete space `ℕ` and of the Cantor space, a compact Hausdorff space, are not objects, and
  its isomorphisms are the stable homotopy equivalences.  The formal suspension
  `(X, n) ↦ (X, n + 1)` is an equivalence of it with itself.
* The stable stems: the stable maps `(S⁰, n) ⟶ (K, 0)` for `n ≥ 0` are the stable homotopy
  classes of maps `Sⁿ ⟶ K`, and at each stage `(p, q)` they come from Mathlib's homotopy group
  `π_p (Σ^q K)`; for `n < m` there is one stable map `(S⁰, n) ⟶ (S⁰, m)`.
* For a cofibre sequence `P → Q → R` the composite stable map is zero, and a stable map out of
  `(Q, n)` that vanishes on `(P, n)` extends over `(R, n)`.
-/

namespace FormalSuspensionSanity

universe u v w

open Topology Topology.FormalSuspension AlgebraicTopology CategoryTheory

section Relation

variable (E F G : FormalSuspension.{u})

/-- Stable homotopy equivalence is reflexive. -/
theorem stablyEquivalent_refl : E.StablyEquivalent E :=
  StablyEquivalent.refl E

/-- Stable homotopy equivalence is symmetric. -/
theorem stablyEquivalent_symm (h : E.StablyEquivalent F) : F.StablyEquivalent E :=
  h.symm

/-- Stable homotopy equivalence is transitive. -/
theorem stablyEquivalent_trans (h : E.StablyEquivalent F) (h' : F.StablyEquivalent G) :
    E.StablyEquivalent G :=
  h.trans h'

/-- Pointed spaces that are homotopy equivalent as pointed spaces are stably homotopy
equivalent, with the same number of formal suspensions. -/
theorem stablyEquivalent_of_basedHomotopyEquiv (X Y : PointedTopCat.{u}) (n : ℤ)
    (h : Nonempty (ContinuousMap.BasedHomotopyEquiv X.pt Y.pt)) :
    StablyEquivalent ⟨X, n⟩ ⟨Y, n⟩ :=
  FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl h

/-- The reduced suspension of the space is one formal suspension: `(Σ X, n)` is stably
homotopy equivalent to the formal suspension of `(X, n)`. -/
theorem stablyEquivalent_suspension_suspend (X : PointedTopCat.{u}) (n : ℤ) :
    StablyEquivalent ⟨PointedTopCat.suspension.obj X, n⟩ ((⟨X, n⟩ : FormalSuspension).suspend 1) :=
  stablyEquivalent_suspension X n

/-- The `k`-fold reduced suspension of the space is `k` formal suspensions; in particular a
`k`-fold formal desuspension of the `k`-fold suspension of `X` gives back `X`. -/
theorem stablyEquivalent_iteratedSuspension_suspend (X : PointedTopCat.{u}) (k : ℕ) :
    StablyEquivalent ⟨(PointedTopCat.iteratedSuspension k).obj X, -k⟩ ⟨X, 0⟩ := by
  have h := stablyEquivalent_iteratedSuspension X k (-k)
  rwa [neg_add_cancel] at h

/-- Stable homotopy equivalence is kept and detected by formal suspension and
desuspension. -/
theorem stablyEquivalent_suspend_iff (m : ℤ) :
    (E.suspend m).StablyEquivalent (F.suspend m) ↔ E.StablyEquivalent F :=
  ⟨stablyEquivalent_of_suspend, fun h => h.suspend m⟩

/-- Stable homotopy equivalence in the indexing of the Spanier–Whitehead category: `(X, a)` and
`(Y, b)` are stably homotopy equivalent exactly when, for some integer `k` with `k + a ≥ 0` and
`k + b ≥ 0`, the `(k + a)`-fold suspension of `X` and the `(k + b)`-fold suspension of `Y` are
homotopy equivalent as pointed spaces. -/
theorem stablyEquivalent_iff_exists_stage :
    E.StablyEquivalent F ↔ ∃ k : ℤ, 0 ≤ k + E.degree ∧ 0 ≤ k + F.degree ∧
      Nonempty (ContinuousMap.BasedHomotopyEquiv
        ((PointedTopCat.iteratedSuspension (k + E.degree).toNat).obj E.space).pt
        ((PointedTopCat.iteratedSuspension (k + F.degree).toNat).obj F.space).pt) := by
  constructor
  · rintro ⟨p, q, hd, he⟩
    refine ⟨p - E.degree, by omega, by omega, ?_⟩
    have hp : (p - E.degree + E.degree).toNat = p := by omega
    have hq : (p - E.degree + F.degree).toNat = q := by omega
    rw [hp, hq]
    exact he
  · rintro ⟨k, hE, hF, he⟩
    exact ⟨(k + E.degree).toNat, (k + F.degree).toNat, by omega, he⟩

/-- **Isomorphism in the Spanier–Whitehead category.**  `(X, a)` and `(Y, b)` are stably
homotopy equivalent exactly when they are isomorphic for the morphisms
`colim_k [Σ^(k + a) X, Σ^(k + b) Y]`: there are an integer `k` with `k + a ≥ 0` and
`k + b ≥ 0`, pointed maps `f : Σ^(k + a) X → Σ^(k + b) Y` and `g : Σ^(k + b) Y → Σ^(k + a) X`
representing two stable maps, and a number `j` of further suspensions after which `g ∘ f` and
`f ∘ g` are homotopic to the identity maps by pointed homotopies, so that the two stable maps
are inverse to each other. -/
theorem stablyEquivalent_iff_exists_stable_inverse :
    E.StablyEquivalent F ↔ ∃ (k : ℤ) (_ : 0 ≤ k + E.degree) (_ : 0 ≤ k + F.degree)
      (f : (PointedTopCat.iteratedSuspension (k + E.degree).toNat).obj E.space ⟶
        (PointedTopCat.iteratedSuspension (k + F.degree).toNat).obj F.space)
      (g : (PointedTopCat.iteratedSuspension (k + F.degree).toNat).obj F.space ⟶
        (PointedTopCat.iteratedSuspension (k + E.degree).toNat).obj E.space) (j : ℕ),
      ContinuousMap.BasedHomotopic ((PointedTopCat.iteratedSuspension j).map (f ≫ g)).right.hom
        (ContinuousMap.id _) (PointedTopCat.pt _) (PointedTopCat.pt _) ∧
      ContinuousMap.BasedHomotopic ((PointedTopCat.iteratedSuspension j).map (g ≫ f)).right.hom
        (ContinuousMap.id _) (PointedTopCat.pt _) (PointedTopCat.pt _) :=
  FormalSuspension.stablyEquivalent_iff_exists_stable_inverse E F

end Relation

section Suspend

variable (E : FormalSuspension.{u})

/-- Formal suspension keeps the space. -/
theorem suspend_space (m : ℤ) : (E.suspend m).space = E.space :=
  rfl

/-- Formal suspension adds to the degree. -/
theorem suspend_degree (m : ℤ) : (E.suspend m).degree = E.degree + m :=
  rfl

/-- Suspending formally zero times changes nothing. -/
theorem suspend_zero : E.suspend 0 = E :=
  FormalSuspension.suspend_zero E

/-- Formal suspensions compose by adding the numbers of suspensions. -/
theorem suspend_suspend (m m' : ℤ) : (E.suspend m).suspend m' = E.suspend (m + m') :=
  FormalSuspension.suspend_suspend E m m'

/-- A formal desuspension undoes a formal suspension. -/
theorem suspend_suspend_neg (m : ℤ) : (E.suspend m).suspend (-m) = E := by
  rw [FormalSuspension.suspend_suspend, add_neg_cancel, FormalSuspension.suspend_zero]

end Suspend

section Cohomology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
  (E F : FormalSuspension.{u})

/-- The reduced cohomology of `(X, n)` in degree `k + n` is the cohomology of `X` relative to
its base point in degree `k`. -/
theorem nonempty_reducedCohomology_linearEquiv (k : ℕ) :
    Nonempty (E.reducedCohomology R A (k + E.degree) ≃ₗ[R]
      relativeCohomology R E.space.right A {E.space.pt} k) :=
  ⟨reducedCohomologyEquiv R A E rfl⟩

/-- The reduced cohomology of `(X, n)` vanishes in the degrees below `n`. -/
theorem subsingleton_reducedCohomology_of_lt {i : ℤ} (h : i < E.degree) :
    Subsingleton (E.reducedCohomology R A i) :=
  subsingleton_reducedCohomology R A E h

/-- The reduced cohomology of a space without formal suspensions, in a degree `k ≥ 0`, is the
cohomology of the space relative to its base point. -/
theorem nonempty_reducedCohomology_zero_linearEquiv (X : PointedTopCat.{u}) (k : ℕ) :
    Nonempty ((⟨X, 0⟩ : FormalSuspension).reducedCohomology R A k ≃ₗ[R]
      relativeCohomology R X.right A {X.pt} k) :=
  ⟨reducedCohomologyEquiv R A ⟨X, 0⟩ (add_zero _)⟩

/-- Suspending formally `m` times moves the reduced cohomology up by `m` degrees. -/
theorem nonempty_reducedCohomology_suspend_linearEquiv (m i : ℤ) :
    Nonempty ((E.suspend m).reducedCohomology R A (i + m) ≃ₗ[R] E.reducedCohomology R A i) :=
  ⟨reducedCohomologySuspendEquiv R A E m i⟩

/-- **Invariance.**  Stably homotopy equivalent formal suspensions of well-pointed spaces have
isomorphic reduced cohomology in every degree.  The hypothesis on the base points is needed:
the reduced suspension of a badly pointed space need not have the cohomology of the space
moved up by one degree. -/
theorem nonempty_reducedCohomology_linearEquiv_of_stablyEquivalent
    (hE : E.space.IsWellPointed) (hF : F.space.IsWellPointed) (h : E.StablyEquivalent F)
    (i : ℤ) : Nonempty (E.reducedCohomology R A i ≃ₗ[R] F.reducedCohomology R A i) :=
  h.nonempty_reducedCohomology_linearEquiv R A hE hF i

/-- **The suspension isomorphism**, for formal suspensions: the reduced cohomology of
`(Σ X, n)` in degree `i + 1` is the reduced cohomology of `(X, n)` in degree `i`, for a
well-pointed space `X`. -/
theorem nonempty_reducedCohomology_suspension_linearEquiv (X : PointedTopCat.{u})
    (hX : X.IsWellPointed) (n i : ℤ) :
    Nonempty ((⟨PointedTopCat.suspension.obj X, n⟩ : FormalSuspension).reducedCohomology R A
      (i + 1) ≃ₗ[R] (⟨X, n⟩ : FormalSuspension).reducedCohomology R A i) := by
  obtain ⟨e⟩ := (stablyEquivalent_suspension X n).nonempty_reducedCohomology_linearEquiv R A
    (E := ⟨PointedTopCat.suspension.obj X, n⟩) (F := ⟨X, n + 1⟩) hX.suspension hX (i + 1)
  exact ⟨e.trans (reducedCohomologySuspendEquiv R A ⟨X, n⟩ 1 i)⟩

end Cohomology

section Spheres

/-- The sphere of dimension zero: the two points `true` and `false`, with base point `true`. -/
def sphereZero : PointedTopCat.{0} :=
  PointedTopCat.of Bool true

/-- The one-point space. -/
def point : PointedTopCat.{0} :=
  PointedTopCat.of PUnit PUnit.unit

/-- The formal `n`-fold suspension `(S⁰, n)` of the sphere spectrum `(S⁰, 0)`. -/
def sphereSpectrum (n : ℤ) : FormalSuspension.{0} :=
  ⟨sphereZero, n⟩

/-- The sphere of dimension zero is discrete. -/
theorem discreteTopology_sphereZero : DiscreteTopology sphereZero.right :=
  inferInstanceAs (DiscreteTopology Bool)

/-- The sphere of dimension zero has the two points `true`, its base point, and `false`. -/
theorem sphereZero_eq_or (x : sphereZero.right) : x = sphereZero.pt ∨ x = (false : Bool) := by
  cases (x : Bool)
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The two points of the sphere of dimension zero are different. -/
theorem sphereZero_pt_ne : sphereZero.pt ≠ (false : Bool) :=
  Bool.noConfusion

/-- The one-point space has one point. -/
theorem subsingleton_point : Subsingleton point.right :=
  inferInstanceAs (Subsingleton PUnit)

/-- The sphere of dimension zero has the structure of a finite CW complex, with its two points
as cells: the pairs `(S⁰, n)` are objects of the Spanier–Whitehead category. -/
theorem exists_finite_cwComplex_sphereZero :
    ∃ _ : Topology.CWComplex (Set.univ : Set sphereZero.right),
      Topology.RelCWComplex.Finite (Set.univ : Set sphereZero.right) :=
  have := discreteTopology_sphereZero
  have : Finite sphereZero.right := inferInstanceAs (Finite Bool)
  Topology.CWComplex.exists_finite_of_finite_discrete _

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- **The sphere spectrum.**  The reduced cohomology of `(S⁰, n)` in degree `n` is the
coefficient module. -/
theorem nonempty_reducedCohomology_sphereSpectrum_linearEquiv (n : ℤ) :
    Nonempty ((sphereSpectrum n).reducedCohomology R A n ≃ₗ[R] A) :=
  haveI := discreteTopology_sphereZero
  nonempty_reducedCohomology_linearEquiv_of_two_points R A sphereZero sphereZero_pt_ne
    sphereZero_eq_or n

/-- The reduced cohomology of `(S⁰, n)` vanishes in every degree other than `n`. -/
theorem subsingleton_reducedCohomology_sphereSpectrum {n i : ℤ} (h : i ≠ n) :
    Subsingleton ((sphereSpectrum n).reducedCohomology R A i) :=
  haveI := discreteTopology_sphereZero
  subsingleton_reducedCohomology_of_two_points R A sphereZero sphereZero_eq_or h

/-- The reduced cohomology of a formal suspension of the one-point space vanishes in all
degrees: reduced cohomology is taken relative to the base point. -/
theorem subsingleton_reducedCohomology_point (n i : ℤ) :
    Subsingleton ((⟨point, n⟩ : FormalSuspension).reducedCohomology R A i) := by
  by_cases h : n ≤ i
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) + n = i := ⟨(i - n).toNat, by omega⟩
    have := subsingleton_point
    have := relativeCohomology.subsingleton_of_forall_mem R A
      (S := ({point.pt} : Set point.right)) (fun x => Subsingleton.elim x point.pt) k
    exact (reducedCohomologyEquiv R A ⟨point, n⟩ hk).toEquiv.subsingleton
  · exact subsingleton_reducedCohomology R A ⟨point, n⟩ (lt_of_not_ge h)

/-- The sphere of dimension `k`, the `k`-fold reduced suspension of the sphere of dimension
zero, has reduced cohomology the coefficient module in degree `k`. -/
theorem nonempty_reducedCohomology_sphere_linearEquiv (k : ℕ) :
    Nonempty ((⟨(PointedTopCat.iteratedSuspension k).obj sphereZero, 0⟩ :
      FormalSuspension).reducedCohomology R A k ≃ₗ[R] A) := by
  have := discreteTopology_sphereZero
  have hS : sphereZero.IsWellPointed := PointedTopCat.isWellPointed_of_discreteTopology _
  have hst : StablyEquivalent (⟨(PointedTopCat.iteratedSuspension k).obj sphereZero, 0⟩ :
      FormalSuspension) (sphereSpectrum k) :=
    ⟨0, k, by simp [sphereSpectrum], ContinuousMap.nonempty_basedHomotopyEquiv_refl _⟩
  obtain ⟨e⟩ := hst.nonempty_reducedCohomology_linearEquiv R A (hS.iteratedSuspension k) hS k
  obtain ⟨e'⟩ := nonempty_reducedCohomology_sphereSpectrum_linearEquiv R A k
  exact ⟨e.trans e'⟩

/-- The sphere of dimension `k` desuspended `k` times is the sphere spectrum. -/
theorem stablyEquivalent_sphere_desuspension (k : ℕ) :
    StablyEquivalent ⟨(PointedTopCat.iteratedSuspension k).obj sphereZero, -k⟩
      (sphereSpectrum 0) :=
  stablyEquivalent_iteratedSuspension_suspend sphereZero k

/-- **The degree matters.**  The formal suspensions `(S⁰, n)` and `(S⁰, m)` of the sphere
spectrum are stably homotopy equivalent only for `n = m`. -/
theorem stablyEquivalent_sphereSpectrum_iff (n m : ℤ) :
    (sphereSpectrum n).StablyEquivalent (sphereSpectrum m) ↔ n = m := by
  have := discreteTopology_sphereZero
  constructor
  · intro h
    by_contra hnm
    exact not_stablyEquivalent_of_two_points sphereZero sphereZero_pt_ne sphereZero_eq_or hnm h
  · rintro rfl
    exact StablyEquivalent.refl _

/-- The formal suspension of the sphere spectrum is not stably homotopy equivalent to the
sphere spectrum: formal suspension is not the identity. -/
theorem not_stablyEquivalent_suspend_sphereSpectrum :
    ¬ ((sphereSpectrum 0).suspend 1).StablyEquivalent (sphereSpectrum 0) := by
  intro h
  have h' : (sphereSpectrum (0 + 1)).StablyEquivalent (sphereSpectrum 0) := h
  exact absurd ((stablyEquivalent_sphereSpectrum_iff _ _).1 h') (by norm_num)

/-- **The sphere spectrum is not a point.**  No formal suspension of the sphere spectrum is
stably homotopy equivalent to a formal suspension of the one-point space. -/
theorem not_stablyEquivalent_sphereSpectrum_point (n m : ℤ) :
    ¬ (sphereSpectrum n).StablyEquivalent ⟨point, m⟩ :=
  haveI := discreteTopology_sphereZero
  haveI := subsingleton_point
  not_stablyEquivalent_of_subsingleton sphereZero sphereZero_pt_ne sphereZero_eq_or point n m

end Spheres

section StableMaps

variable (E F G : FormalSuspension.{u})

/-- The constant pointed map to the base point. -/
def constMap (A B : PointedTopCat.{u}) : A ⟶ B :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ B.pt)) (by ext ⟨⟩; rfl)

/-- **The colimit is taken over the integers `k` with `a + k ≥ 0` and `b + k ≥ 0`.**  For every
stable map `(X, a) ⟶ (Y, b)` there is an integer `N` such that, at every stage `k ≥ N`, it is
represented by a pointed map `Σ^(a + k) X ⟶ Σ^(b + k) Y`. -/
theorem exists_of_eq_stage (g : E ⟶ F) :
    ∃ N : ℤ, ∀ k, N ≤ k → ∃ (hE : 0 ≤ E.degree + k) (hF : 0 ≤ F.degree + k)
      (f : (PointedTopCat.iteratedSuspension (E.degree + k).toNat).obj E.space ⟶
        (PointedTopCat.iteratedSuspension (F.degree + k).toNat).obj F.space),
      StableMap.of (E.degree + k).toNat (F.degree + k).toNat (by omega) f = g := by
  obtain ⟨N, hN⟩ := StableMap.exists_of_eq_of_le g
  refine ⟨max (N - E.degree) (max (-E.degree) (-F.degree)), fun k hk => ?_⟩
  have hE : 0 ≤ E.degree + k := by omega
  have hF : 0 ≤ F.degree + k := by omega
  obtain ⟨f, hf⟩ := hN (E.degree + k).toNat (F.degree + k).toNat (by omega) (by omega)
  exact ⟨hE, hF, f, hf⟩

/-- **Equality in the colimit.**  Two pointed maps `Σ^p X ⟶ Σ^q Y` represent the same stable
map exactly when some iterated suspensions of them are homotopic through pointed maps. -/
theorem of_eq_of_iff (p q : ℕ) (h : E.degree - p = F.degree - q)
    (f f' : (PointedTopCat.iteratedSuspension p).obj E.space ⟶
      (PointedTopCat.iteratedSuspension q).obj F.space) :
    StableMap.of p q h f = StableMap.of p q h f' ↔
      ∃ j : ℕ, PointedTopCat.homotopic ((PointedTopCat.iteratedSuspension j).map f)
        ((PointedTopCat.iteratedSuspension j).map f') :=
  StableMap.of_eq_of_iff p q h f f'

/-- **The maps of the colimit are the suspensions.**  A pointed map `Σ^p X ⟶ Σ^q Y` and its
reduced suspension `Σ^(p + 1) X ⟶ Σ^(q + 1) Y` represent the same stable map. -/
theorem of_suspension_map (p q : ℕ) (h : E.degree - p = F.degree - q)
    (f : (PointedTopCat.iteratedSuspension p).obj E.space ⟶
      (PointedTopCat.iteratedSuspension q).obj F.space) :
    StableMap.of (p + 1) (q + 1) (by push_cast; omega) (PointedTopCat.suspension.map f) =
      StableMap.of p q h f :=
  StableMap.of_suspension_map p q h f _

/-- **Composition at one stage.**  Stable maps represented at one stage are composed by
composing the pointed maps. -/
theorem of_comp_of (p q r : ℕ) (h : E.degree - p = F.degree - q)
    (h' : F.degree - q = G.degree - r)
    (f : (PointedTopCat.iteratedSuspension p).obj E.space ⟶
      (PointedTopCat.iteratedSuspension q).obj F.space)
    (g : (PointedTopCat.iteratedSuspension q).obj F.space ⟶
      (PointedTopCat.iteratedSuspension r).obj G.space) :
    StableMap.of p q h f ≫ StableMap.of q r h' g = StableMap.of p r (h.trans h') (f ≫ g) :=
  StableMap.of_comp_of p q r h h' f g

/-- **Composition at a common stage.**  A stable map represented by `f : Σ^p X ⟶ Σ^q Y` and a
stable map represented one stage later by `g : Σ^(q + 1) Y ⟶ Σ^r Z` are composed by suspending
`f` to the stage of `g`. -/
theorem of_comp_of_succ (p q r : ℕ) (h : E.degree - p = F.degree - q)
    (h' : F.degree - (q + 1 : ℕ) = G.degree - r)
    (f : (PointedTopCat.iteratedSuspension p).obj E.space ⟶
      (PointedTopCat.iteratedSuspension q).obj F.space)
    (g : (PointedTopCat.iteratedSuspension (q + 1)).obj F.space ⟶
      (PointedTopCat.iteratedSuspension r).obj G.space) :
    StableMap.of p q h f ≫ StableMap.of (q + 1) r h' g =
      StableMap.of (p + 1) r (by push_cast at h' ⊢; omega) (PointedTopCat.suspension.map f ≫ g) := by
  rw [← StableMap.of_suspension_map p q h f (by push_cast; omega)]
  exact StableMap.of_comp_of (p + 1) (q + 1) r _ h' _ g

/-- The identity stable map is represented at every stage by the identity map. -/
theorem of_id_eq_id (p : ℕ) :
    StableMap.of p p rfl (𝟙 ((PointedTopCat.iteratedSuspension p).obj E.space)) = 𝟙 E :=
  StableMap.of_id_eq_id E p

/-- **Stable homotopy equivalence is isomorphism.**  Two formal suspensions are stably
homotopy equivalent exactly when they are isomorphic in the category of formal suspensions and
stable maps. -/
theorem stablyEquivalent_iff_nonempty_iso : E.StablyEquivalent F ↔ Nonempty (E ≅ F) :=
  FormalSuspension.stablyEquivalent_iff_nonempty_iso E F

/-- **Suspension.**  In the category of formal suspensions and stable maps, the formal
suspension `(Σ X, n)` of the reduced suspension of `X` is isomorphic to `(X, n + 1)`. -/
theorem nonempty_iso_suspension (X : PointedTopCat.{u}) (n : ℤ) :
    Nonempty ((⟨PointedTopCat.suspension.obj X, n⟩ : FormalSuspension) ≅ ⟨X, n + 1⟩) :=
  (FormalSuspension.stablyEquivalent_iff_nonempty_iso _ _).1
    (FormalSuspension.stablyEquivalent_suspension X n)

/-- **Suspension is invertible.**  The formal suspension `(Σ^k X, n)` of the `k`-fold reduced
suspension of `X` is isomorphic to `(X, n + k)`. -/
theorem nonempty_iso_iteratedSuspension (X : PointedTopCat.{u}) (k : ℕ) (n : ℤ) :
    Nonempty ((⟨(PointedTopCat.iteratedSuspension k).obj X, n⟩ : FormalSuspension) ≅
      ⟨X, n + k⟩) :=
  (FormalSuspension.stablyEquivalent_iff_nonempty_iso _ _).1
    (FormalSuspension.stablyEquivalent_iteratedSuspension X k n)

/-- **The suspension functor.**  The formal suspension `(X, n) ↦ (X, n + m)` is a functor of the
category of formal suspensions and stable maps; the stable map of a pointed map
`Σ^p X ⟶ Σ^q Y` goes to the stable map of the same pointed map. -/
theorem suspendFunctor_obj_map (m : ℤ) (p q : ℕ) (h : E.degree - p = F.degree - q)
    (f : (PointedTopCat.iteratedSuspension p).obj E.space ⟶
      (PointedTopCat.iteratedSuspension q).obj F.space) :
    (suspendFunctor m).obj E = E.suspend m ∧
      (suspendFunctor m).map (StableMap.of p q h f) =
        StableMap.of (E := E.suspend m) (F := F.suspend m) p q
          (by change E.degree + m - p = F.degree + m - q; omega) f :=
  ⟨rfl, rfl⟩

/-- **Suspension is an equivalence.**  The formal suspension functor `(X, n) ↦ (X, n + m)` is
an equivalence of the category of formal suspensions and stable maps with itself. -/
theorem isEquivalence_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).IsEquivalence :=
  inferInstance

/-- **The suspension functor is the reduced suspension of spaces.**  There are isomorphisms
`(Σ X, n) ≅ (X, n + 1)`, natural in the pointed space `X`: the stable map of the reduced
suspension `Σ f` of a pointed map `f` corresponds to the formal suspension of the stable map
of `f`. -/
theorem exists_iso_suspension_natural (n : ℤ) :
    ∃ η : ∀ X : PointedTopCat.{u},
        (⟨PointedTopCat.suspension.obj X, n⟩ : FormalSuspension) ≅ ⟨X, n + 1⟩,
      ∀ (X Y : PointedTopCat.{u}) (f : X ⟶ Y),
        StableMap.of (E := ⟨PointedTopCat.suspension.obj X, n⟩)
            (F := ⟨PointedTopCat.suspension.obj Y, n⟩) 0 0 rfl
            (PointedTopCat.suspension.map f) ≫ (η Y).hom =
          (η X).hom ≫
            (suspendFunctor 1).map (StableMap.of (E := ⟨X, n⟩) (F := ⟨Y, n⟩) 0 0 rfl f) :=
  ⟨fun X => suspensionIso X n, fun _ _ f => suspensionIso_hom_naturality f n⟩

/-- **The identity map of `Σ^k X` is an isomorphism `(Σ^k X, n) ≅ (X, n + k)`.**  The stable
map `(Σ^k X, n) ⟶ (X, n + k)` which the identity map of the `k`-fold reduced suspension of `X`
represents is an isomorphism of the category of formal suspensions and stable maps. -/
theorem isIso_of_id_iteratedSuspension (X : PointedTopCat.{u}) (k : ℕ) (n : ℤ) :
    IsIso (StableMap.of (E := ⟨(PointedTopCat.iteratedSuspension k).obj X, n⟩)
      (F := ⟨X, n + k⟩) 0 k (by push_cast; omega)
      (𝟙 ((PointedTopCat.iteratedSuspension k).obj X))) :=
  (iteratedSuspensionIso X k n).isIso_hom

/-- **Every formal suspension is a double suspension.**  The formal suspension `(X, n)` is
isomorphic to the formal suspension `(Σ² X, n - 2)` of the double reduced suspension of `X`. -/
theorem nonempty_iso_double_suspension (X : PointedTopCat.{u}) (n : ℤ) :
    Nonempty ((⟨X, n⟩ : FormalSuspension) ≅
      ⟨(PointedTopCat.iteratedSuspension 2).obj X, n - 2⟩) := by
  have h : (⟨X, n⟩ : FormalSuspension) = ⟨X, n - 2 + (2 : ℕ)⟩ := by
    congr 1
    push_cast
    ring
  rw [h]
  exact ⟨(iteratedSuspensionIso X 2 (n - 2)).symm⟩

/-- **The stable maps are not all equal.**  The identity of a formal suspension `(S⁰, n)` of
the sphere spectrum is not the zero stable map: it is not represented at any stage by the
constant map. -/
theorem id_sphereSpectrum_ne_of_constMap (n : ℤ) (p : ℕ) :
    𝟙 (sphereSpectrum n) ≠ StableMap.of p p rfl (constMap _ _) := by
  intro h
  have := subsingleton_point
  exact not_stablyEquivalent_sphereSpectrum_point n 0
    (stablyEquivalent_of_of_id_eq_of_constHom p h point 0)

/-- **Stable maps are classes of pointed maps.**  The formal suspensions do not all have at
most one stable map between them. -/
theorem not_forall_subsingleton_hom :
    ¬ ∀ (E F : FormalSuspension.{0}), Subsingleton (E ⟶ F) := fun h =>
  id_sphereSpectrum_ne_of_constMap 0 0 ((h _ _).elim _ _)

/-- The identity of a formal suspension of the one-point space is the zero stable map. -/
theorem id_point_eq_of_constMap (n : ℤ) :
    𝟙 (⟨point, n⟩ : FormalSuspension) =
      StableMap.of (E := ⟨point, n⟩) (F := ⟨point, n⟩) 0 0 rfl (constMap point point) := by
  have h : 𝟙 point = constMap point point := by
    ext x
    rfl
  exact (StableMap.of_id_eq_id ⟨point, n⟩ 0).symm.trans (congrArg (StableMap.of 0 0 rfl) h)

/-- **A point is a zero object.**  A formal suspension of the one-point space has exactly one
stable map to every formal suspension. -/
theorem subsingleton_hom_point (n : ℤ) (F : FormalSuspension.{0}) :
    Subsingleton ((⟨point, n⟩ : FormalSuspension) ⟶ F) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨N, hN⟩ := StableMap.exists_of_eq_of_le φ
  obtain ⟨M, hM⟩ := StableMap.exists_of_eq_of_le ψ
  obtain ⟨p, q, hd, hp, hq⟩ : ∃ p q : ℕ, n - p = F.degree - q ∧ N ≤ p ∧ M ≤ p :=
    ⟨N + M + (n - F.degree).toNat, N + M + (F.degree - n).toNat, by push_cast; omega, by omega,
      by omega⟩
  obtain ⟨f, rfl⟩ := hN p q hd hp
  obtain ⟨g, rfl⟩ := hM p q hd hq
  have := subsingleton_point
  have := PointedTopCat.subsingleton_iteratedSuspension point p
  refine congrArg (StableMap.of p q hd) ?_
  ext x
  rw [Subsingleton.elim x (PointedTopCat.pt _), PointedTopCat.hom_pt, PointedTopCat.hom_pt]

/-- **Stable homotopy classes of maps of spaces.**  The stable maps `(X, 0) ⟶ (Y, 0)` are the
elements of `colim_k [Σ^k X, Σ^k Y]`: each is represented by a pointed map `Σ^k X ⟶ Σ^k Y`. -/
theorem exists_of_eq_of_degree_zero (X Y : PointedTopCat.{u})
    (φ : (⟨X, 0⟩ : FormalSuspension) ⟶ ⟨Y, 0⟩) :
    ∃ (k : ℕ) (f : (PointedTopCat.iteratedSuspension k).obj X ⟶
        (PointedTopCat.iteratedSuspension k).obj Y),
      StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) k k rfl f = φ := by
  obtain ⟨p, q, h, f, rfl⟩ := StableMap.exists_of_eq φ
  have hpq : p = q := by
    have h' : (0 : ℤ) - p = 0 - q := h
    omega
  subst hpq
  exact ⟨p, f, rfl⟩

end StableMaps

section Stems

/-- **The stems of negative degree vanish.**  For `n < m` all stable maps
`(S⁰, n) ⟶ (S⁰, m)` are equal. -/
theorem subsingleton_hom_sphereSpectrum_of_lt {n m : ℤ} (h : n < m) :
    Subsingleton (sphereSpectrum n ⟶ sphereSpectrum m) :=
  subsingleton_hom_bool_of_lt h

/-- **The stages are homotopy groups.**  There is a generalized loop `κ` in `Σ^p S⁰` through
which, for every pointed space `Y`, the pointed homotopy classes of the maps `Σ^p S⁰ ⟶ Y` are
in bijection with the homotopy group `π_p Y`: every class of generalized loops is reached, and
two pointed maps are homotopic exactly when they give the same element of `π_p Y`. -/
theorem exists_homotopyGroup_stage (p : ℕ) :
    ∃ κ : GenLoop (Fin p) ((PointedTopCat.iteratedSuspension p).obj sphereZero).right
        ((PointedTopCat.iteratedSuspension p).obj sphereZero).pt,
      ∀ Y : PointedTopCat.{0},
        (∀ γ : GenLoop (Fin p) Y.right Y.pt,
          ∃ f : (PointedTopCat.iteratedSuspension p).obj sphereZero ⟶ Y,
            ContinuousMap.HomotopicRel (f.right.hom.comp κ.1) γ.1 (Cube.boundary (Fin p))) ∧
        ∀ f g : (PointedTopCat.iteratedSuspension p).obj sphereZero ⟶ Y,
          PointedTopCat.homotopic f g ↔ ContinuousMap.HomotopicRel (f.right.hom.comp κ.1)
            (g.right.hom.comp κ.1) (Cube.boundary (Fin p)) :=
  PointedTopCat.exists_cube_classifying p

/-- **The stable stems.**  The stable maps `(S⁰, n) ⟶ (K, 0)` are the stable homotopy classes
of maps `Σ^n S⁰ ⟶ K`, the colimit over `k` of the sets `[Σ^(n + k) S⁰, Σ^k K]`; the class of a
pointed map `Σ^n S⁰ ⟶ K` goes to the stable map of this map. -/
theorem exists_equiv_stems (n : ℕ) (K : PointedTopCat.{0}) :
    ∃ e : StableHomotopyClasses ((PointedTopCat.iteratedSuspension n).obj sphereZero) K ≃
        (sphereSpectrum n ⟶ (⟨K, 0⟩ : FormalSuspension)),
      ∀ f : (PointedTopCat.iteratedSuspension n).obj sphereZero ⟶ K,
        e (StableHomotopyClasses.of 0 f) =
          StableMap.of (E := sphereSpectrum n) (F := ⟨K, 0⟩) n 0
            (by simp [sphereSpectrum]) f := by
  let S : FormalSuspension := ⟨(PointedTopCat.iteratedSuspension n).obj sphereZero, 0⟩
  let e : sphereSpectrum n ≅ S :=
    { hom := StableMap.of n 0 (by simp [S, sphereSpectrum]) (𝟙 _)
      inv := StableMap.of 0 n (by simp [S, sphereSpectrum]) (𝟙 _)
      hom_inv_id := (StableMap.comp_of_of n 0 n _ _ _ _).trans
        ((congrArg (StableMap.of n n _) (Category.id_comp _)).trans
          (StableMap.of_id (sphereSpectrum n) n))
      inv_hom_id := (StableMap.comp_of_of 0 n 0 _ _ _ _).trans
        (congrArg (StableMap.of 0 0 _) (Category.id_comp _)) }
  refine ⟨(StableHomotopyClasses.stableMapEquiv _ K).trans
    ⟨fun φ => e.hom ≫ φ, fun φ => e.inv ≫ φ, fun φ => e.inv_hom_id_assoc φ,
      fun φ => e.hom_inv_id_assoc φ⟩, fun f => ?_⟩
  exact (StableMap.comp_of_of (E := sphereSpectrum n) (F := S) (G := ⟨K, 0⟩) n 0 0 _ _ _ f).trans
    (congrArg (StableMap.of n 0 _) (Category.id_comp f))

end Stems

section Cofibre

/-- **The maps of a cofibre sequence compose to zero.** -/
theorem of_comp_of_cofibre {P Q R : PointedTopCat.{u}} {i : P ⟶ Q} {c : Q ⟶ R}
    (h : IsCofibreSequence i.right.hom c.right.hom) (n : ℤ) :
    StableMap.of (E := ⟨P, n⟩) (F := ⟨Q, n⟩) 0 0 rfl i ≫
        StableMap.of (E := ⟨Q, n⟩) (F := ⟨R, n⟩) 0 0 rfl c =
      StableMap.of (E := ⟨P, n⟩) (F := ⟨R, n⟩) 0 0 rfl (constMap _ _) :=
  StableMap.of_comp_of_cofibre h n

/-- **Cofibre sequences give exact sequences of stable maps.**  For a cofibre sequence
`P → Q → R`, a stable map out of `(Q, n)` whose restriction to `(P, n)` is represented by a
constant map is the restriction of a stable map out of `(R, n)`. -/
theorem exists_extension_over_cofibre {P Q R : PointedTopCat.{u}} {i : P ⟶ Q} {c : Q ⟶ R}
    (h : IsCofibreSequence i.right.hom c.right.hom) (n : ℤ) (F : FormalSuspension.{u})
    (φ : (⟨Q, n⟩ : FormalSuspension) ⟶ F) (p q : ℕ) (hd : n - p = F.degree - q)
    (hφ : StableMap.of (E := ⟨P, n⟩) (F := ⟨Q, n⟩) 0 0 rfl i ≫ φ =
      StableMap.of (E := ⟨P, n⟩) (F := F) p q hd (constMap _ _)) :
    ∃ ψ : (⟨R, n⟩ : FormalSuspension) ⟶ F,
      StableMap.of (E := ⟨Q, n⟩) (F := ⟨R, n⟩) 0 0 rfl c ≫ ψ = φ := by
  have key : ∀ j, ∃ hj : n - (p + j : ℕ) = F.degree - (q + j : ℕ),
      StableMap.of (E := ⟨P, n⟩) (F := F) (p + j) (q + j) hj (constMap _ _) =
        StableMap.of (E := ⟨P, n⟩) (F := F) p q hd (constMap _ _) := by
    intro j
    induction j with
    | zero => exact ⟨hd, rfl⟩
    | succ j ih =>
      obtain ⟨hj, ih⟩ := ih
      refine ⟨by push_cast at hj ⊢; omega, ?_⟩
      refine (congrArg (StableMap.of (E := ⟨P, n⟩) (F := F) (p + j + 1) (q + j + 1) _)
        (PointedTopCat.suspension_map_constHom _ _).symm).trans ?_
      exact (StableMap.of_suspension_map (E := ⟨P, n⟩) (F := F) (p + j) (q + j) hj _ _).trans ih
  obtain ⟨N, hN⟩ := StableMap.exists_of_eq_of_le φ
  obtain ⟨hj, hj'⟩ := key N
  obtain ⟨f, rfl⟩ := hN (p + N) (q + N) hj (Nat.le_add_left N p)
  exact StableMap.exists_comp_eq_of_comp_eq_constHom h (p + N) (q + N) hj f (hφ.trans hj'.symm)

end Cofibre

section FiniteSpectra

/-- The space of an object of the Spanier–Whitehead category is a compact Hausdorff space. -/
theorem compactSpace_t2Space_finiteSpectrum (P : FiniteSpectrum.{u}) :
    CompactSpace P.obj.space.right ∧ T2Space P.obj.space.right := by
  obtain ⟨h, C, hC⟩ := P.property
  exact ⟨@Topology.CWComplex.compactSpace _ _ C hC, h⟩

/-- **The sphere spectrum.**  The formal suspensions `(S⁰, n)` of the sphere spectrum are
objects of the Spanier–Whitehead category. -/
theorem exists_finiteSpectrum_obj_eq_sphereSpectrum (n : ℤ) :
    ∃ P : FiniteSpectrum.{0}, P.obj = sphereSpectrum n := by
  have := discreteTopology_sphereZero
  exact ⟨⟨sphereSpectrum n, (inferInstance : T2Space sphereZero.right),
    exists_finite_cwComplex_sphereZero⟩, rfl⟩

/-- **The spheres.**  The formal suspensions `(Sⁿ, k)` of the sphere `Sⁿ`, the one-point
compactification of `ℝⁿ` with the point at infinity as its base point, are objects of the
Spanier–Whitehead category. -/
theorem exists_finiteSpectrum_obj_eq_sphere (n : ℕ) (k : ℤ) :
    ∃ P : FiniteSpectrum.{0},
      P.obj = ⟨PointedTopCat.of (OnePoint (Fin n → ℝ)) OnePoint.infty, k⟩ := by
  obtain ⟨h, C, hC⟩ := ComplementaryLemmas.WSpaceRepresented.sphere_isFiniteCW n
  exact ⟨⟨_, h, C, hC⟩, rfl⟩

/-- **Not every formal suspension is an object of the Spanier–Whitehead category.**  The
formal suspensions of the discrete space of the natural numbers are not: a finite CW complex is
compact. -/
theorem not_exists_finiteSpectrum_obj_eq_nat (n : ℤ) :
    ¬ ∃ P : FiniteSpectrum.{0}, P.obj = ⟨PointedTopCat.of ℕ 0, n⟩ := by
  rintro ⟨P, hP⟩
  have h := (compactSpace_t2Space_finiteSpectrum P).1
  rw [hP] at h
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℕ) h

/-- **Compact Hausdorff spaces need not give objects.**  The Cantor space `ℕ → Bool` is a
compact Hausdorff space, and its formal suspensions are not objects of the Spanier–Whitehead
category: a finite CW complex which is totally disconnected is a finite set. -/
theorem not_exists_finiteSpectrum_obj_eq_cantor (k : ℤ) :
    (CompactSpace (ℕ → Bool) ∧ T2Space (ℕ → Bool)) ∧
      ¬ ∃ P : FiniteSpectrum.{0}, P.obj = ⟨PointedTopCat.of (ℕ → Bool) (fun _ => false), k⟩ := by
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨P, hP⟩
  exact not_isFinite_of_infinite (ℕ → Bool) (fun _ => false) k (hP ▸ P.property)

/-- **The isomorphisms of the Spanier–Whitehead category are the stable homotopy
equivalences.**  Two of its objects are isomorphic exactly when the formal suspensions are
stably homotopy equivalent. -/
theorem finiteSpectrum_nonempty_iso_iff (P Q : FiniteSpectrum.{u}) :
    Nonempty (P ≅ Q) ↔ P.obj.StablyEquivalent Q.obj :=
  ⟨fun ⟨e⟩ => (FormalSuspension.stablyEquivalent_iff_nonempty_iso _ _).2
      ⟨(ObjectProperty.ι _).mapIso e⟩,
    fun h => (FormalSuspension.stablyEquivalent_iff_nonempty_iso _ _).1 h |>.elim
      fun e => ⟨ObjectProperty.isoMk _ e⟩⟩

/-- **The morphisms of the Spanier–Whitehead category are the stable maps.**  Every morphism
`(X, a) ⟶ (Y, b)` of the Spanier–Whitehead category is represented by a pointed map
`Σ^p X ⟶ Σ^q Y` with `a - p = b - q`, and every such pointed map represents a morphism. -/
theorem finiteSpectrum_hom_surjective (P Q : FiniteSpectrum.{u}) (φ : P.obj ⟶ Q.obj) :
    (∃ ψ : P ⟶ Q, ψ.hom = φ) ∧ ∃ (p q : ℕ) (h : P.obj.degree - p = Q.obj.degree - q)
      (f : (PointedTopCat.iteratedSuspension p).obj P.obj.space ⟶
        (PointedTopCat.iteratedSuspension q).obj Q.obj.space), StableMap.of p q h f = φ :=
  ⟨⟨ObjectProperty.homMk φ, rfl⟩, StableMap.exists_of_eq φ⟩

/-- The objects `(S⁰, n)` and `(S⁰, m)` of the Spanier–Whitehead category are isomorphic only
for `n = m`. -/
theorem finiteSpectrum_sphereSpectrum_iso_iff (n m : ℤ) (P Q : FiniteSpectrum.{0})
    (hP : P.obj = sphereSpectrum n) (hQ : Q.obj = sphereSpectrum m) :
    Nonempty (P ≅ Q) ↔ n = m := by
  rw [finiteSpectrum_nonempty_iso_iff, hP, hQ]
  exact stablyEquivalent_sphereSpectrum_iff n m

/-- **Suspension is an equivalence of the Spanier–Whitehead category.**  The formal suspension
`(X, n) ↦ (X, n + 1)` of the formal suspensions restricts to a functor of the Spanier–Whitehead
category, which is an equivalence of this category with itself. -/
theorem exists_isEquivalence_finiteSpectrum_suspend :
    ∃ S : FiniteSpectrum.{u} ⥤ FiniteSpectrum.{u}, S.IsEquivalence ∧
      S ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙ suspendFunctor 1 :=
  ⟨FiniteSpectrum.suspendFunctor 1, inferInstance, rfl⟩

end FiniteSpectra

end FormalSuspensionSanity

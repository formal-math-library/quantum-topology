/-
Formal suspensions of pointed spaces, stable homotopy equivalence and reduced cohomology.
-/
import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.Topology.SuspensionHomotopy
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Formal suspensions of pointed spaces

A finite spectrum is kept as a pair `(X, n)` of a pointed space `X` and an integer `n`, which
stands for the `n`-fold suspension `Σ^n X` of the suspension spectrum of `X`; for negative `n`
this is a formal desuspension.  For finite CW complexes these pairs are the objects of the
Spanier–Whitehead category.

Two such pairs are stably homotopy equivalent when, after suspending the two spaces a finite
number of times so that the two integers agree, the spaces are homotopy equivalent by pointed
maps and pointed homotopies.  The reduced cohomology of `(X, n)` in degree `i` is the cohomology
of `X` relative to its base point in degree `i - n`.

The pairs are the objects of a category.  A morphism `(X, a) ⟶ (Y, b)` is a stable map, an
element of the colimit `colim_k [Σ^(a + k) X, Σ^(b + k) Y]` of the sets of pointed homotopy
classes of pointed maps over the integers `k` with `a + k ≥ 0` and `b + k ≥ 0`, taken along the
suspension of maps; stable maps are composed at a common stage.  The full subcategory on the
pairs of the finite CW complexes is the Spanier–Whitehead category.

Suspensions are the reduced suspensions `PointedTopCat.suspension` and their iterates
`PointedTopCat.iteratedSuspension`, and pointed homotopy equivalences are the
`ContinuousMap.BasedHomotopyEquiv`.

## Main definitions

* `Topology.FormalSuspension`: a pair `(X, n)`, the formal `n`-fold suspension of `X`.
* `Topology.FormalSuspension.suspend E m`: the `m`-fold formal suspension of `E`.
* `Topology.FormalSuspension.StablyEquivalent E F`: stable homotopy equivalence.
* `Topology.FormalSuspension.reducedCohomology R A E i`: the reduced cohomology of `E` in
  degree `i`, an `R`-module.
* `Topology.FormalSuspension.StableMap E F`: the stable maps from `E` to `F`.
* `Topology.FormalSuspension.StableMap.of p q h f`: the stable map of a pointed map
  `f : Σ^p X ⟶ Σ^q Y`.
* `Topology.FormalSuspension.category`: the category of formal suspensions and stable maps.
* `Topology.FiniteSpectrum`: the Spanier–Whitehead category.
-/

universe u v w

namespace Topology

/-- A *formal suspension* of a pointed space: a pair `(X, n)` of a pointed space `X` and an
integer `n`.  It stands for the `n`-fold suspension `Σ^n X` of `X`, taken formally, so that `n`
may be negative: the pair `(X, -k)` is the `k`-fold formal desuspension of `X`.

See more: lawson-lipshitz-sarkar-burnside p.46 ; schwede-symmetric-spectra p.290
Convention: the space is any pointed space; the pairs whose space is a finite CW complex are the objects of the Spanier–Whitehead category, and no such condition is part of the pair. -/
structure FormalSuspension : Type (u + 1) where
  /-- The pointed space `X`. -/
  space : PointedTopCat.{u}
  /-- The integer `n`: the number of formal suspensions, negative for desuspensions. -/
  degree : ℤ

namespace FormalSuspension

/-- The `m`-fold formal suspension of the formal suspension `(X, n)`, for an integer `m`: the
pair `(X, n + m)`.  For negative `m` it is a formal desuspension. -/
def suspend (E : FormalSuspension.{u}) (m : ℤ) : FormalSuspension.{u} :=
  ⟨E.space, E.degree + m⟩

/-- The formal suspensions `(X, a)` and `(Y, b)` are *stably homotopy equivalent*: there are
natural numbers `p` and `q` with `a - p = b - q` such that the `p`-fold reduced suspension of
`X` and the `q`-fold reduced suspension of `Y` are homotopy equivalent as pointed spaces, that
is, by pointed maps that are inverse to each other up to homotopies fixing the base points.
As `(X, a)` stands for `Σ^a X = Σ^(a - p) (Σ^p X)`, this says that the two pairs become equal,
up to a pointed homotopy equivalence of the spaces, after finitely many suspensions.

See more: schwede-symmetric-spectra p.290 ; lawson-lipshitz-sarkar-burnside p.46
See more: lipshitz-sarkar-khovanov-homotopy-type p.28
Convention: a stable homotopy equivalence is asked at one finite stage, as a pointed homotopy equivalence of suspensions of the two spaces; this is an isomorphism for the morphisms `colim_k [Σ^(a + k) X, Σ^(b + k) Y]` of the Spanier–Whitehead category, and it is stated for all pointed spaces. -/
def StablyEquivalent (E : FormalSuspension.{u}) (F : FormalSuspension.{v}) : Prop :=
  ∃ p q : ℕ, E.degree - p = F.degree - q ∧
    Nonempty (ContinuousMap.BasedHomotopyEquiv
      ((PointedTopCat.iteratedSuspension p).obj E.space).pt
      ((PointedTopCat.iteratedSuspension q).obj F.space).pt)

/-- The *reduced cohomology* in degree `i` of the formal suspension `(X, n)`, with coefficients
in a module `A` over a commutative ring `R`: the cohomology `H^(i - n)(X, x₀; A)` of `X`
relative to its base point `x₀` when `i - n ≥ 0`, and the zero module when `i - n < 0`.  It is
written as the module of families of classes `c_k ∈ H^k(X, x₀; A)` indexed by the natural
numbers `k` with `k + n = i`, of which there is at most one.

See more: lipshitz-sarkar-khovanov-homotopy-type p.39 ; lipshitz-sarkar-khovanov-homotopy-type p.2
Convention: the reduced cohomology of a pointed space is its singular cohomology relative to the base point; in the degrees `i < n` the value is the zero module. -/
def reducedCohomology (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (E : FormalSuspension.{u}) (i : ℤ) : Type (max u v) :=
  ∀ k : {k : ℕ // (k : ℤ) + E.degree = i},
    AlgebraicTopology.relativeCohomology R E.space.right A {E.space.pt} k

/-- The addition of the reduced cohomology of a formal suspension: that of the relative
cohomology of the space. -/
noncomputable instance reducedCohomology.instAddCommGroup (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (E : FormalSuspension.{u}) (i : ℤ) :
    AddCommGroup (reducedCohomology R A E i) :=
  Pi.addCommGroup

/-- The module structure of the reduced cohomology of a formal suspension: that of the relative
cohomology of the space. -/
noncomputable instance reducedCohomology.instModule (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (E : FormalSuspension.{u}) (i : ℤ) :
    Module R (reducedCohomology R A E i) :=
  inferInstanceAs (Module R (∀ _, _))

end FormalSuspension

end Topology

open CategoryTheory

namespace Topology

namespace FormalSuspension

open PointedTopCat (iteratedSuspension suspension homotopic)

/-- The pointed maps that represent the stable maps `(X, a) ⟶ (Y, b)`: a pair of natural
numbers `p` and `q` with `a - p = b - q` and a pointed map `Σ^p X ⟶ Σ^q Y`.  The pairs
`(p, q)` are the stages `k = p - a = q - b`, the integers `k` with `a + k ≥ 0` and `b + k ≥ 0`,
and the map goes from `Σ^(a + k) X` to `Σ^(b + k) Y`. -/
def StableMap.Rep (E F : FormalSuspension.{u}) : Type u :=
  (s : {s : ℕ × ℕ // E.degree - s.1 = F.degree - s.2}) ×
    ((iteratedSuspension s.1.1).obj E.space ⟶ (iteratedSuspension s.1.2).obj F.space)

namespace StableMap.Rep

variable {E F G : FormalSuspension.{u}}

/-- The reduced suspension of a pointed map `Σ^p X ⟶ Σ^q Y`, a pointed map
`Σ^(p + 1) X ⟶ Σ^(q + 1) Y` at the next stage. -/
def susp (a : Rep E F) : Rep E F :=
  ⟨⟨(a.1.1.1.succ, a.1.1.2.succ), by have := a.1.2; push_cast; omega⟩, suspension.map a.2⟩

/-- Two pointed maps `Σ^p X ⟶ Σ^q Y` at one stage which are homotopic through pointed maps. -/
def Homotopic (a b : Rep E F) : Prop :=
  ∃ g, homotopic a.2 g ∧ b = ⟨a.1, g⟩

/-- The composite of a pointed map `Σ^p X ⟶ Σ^q Y` and a pointed map `Σ^q Y ⟶ Σ^r Z` at the
same stage. -/
def comp (a : Rep E F) (b : Rep F G) (h : a.1.1.2 = b.1.1.1) : Rep E G :=
  ⟨⟨(a.1.1.1, b.1.1.2), by have := a.1.2; have := b.1.2; omega⟩,
    a.2 ≫ eqToHom (congrArg (fun n => (iteratedSuspension n).obj F.space) h) ≫ b.2⟩

/-- The stage of an iterated suspension of a map. -/
theorem iterate_susp_fst (a : Rep E F) (n : ℕ) :
    (susp^[n] a).1.1 = (a.1.1.1 + n, a.1.1.2 + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((susp^[n] a).1.1.1 + 1, (susp^[n] a).1.1.2 + 1) = _
    rw [ih]
    rfl

end StableMap.Rep

/-- The relation which generates the identification of the pointed maps that represent one
stable map: a map is identified with the maps `Σ^p X ⟶ Σ^q Y` to which it is homotopic through
pointed maps, and with its reduced suspension. -/
def StableMap.Rel (E F : FormalSuspension.{u}) (a b : StableMap.Rep E F) : Prop :=
  a.Homotopic b ∨ b = a.susp

/-- The *stable maps* `(X, a) ⟶ (Y, b)`: the colimit `colim_k [Σ^(a + k) X, Σ^(b + k) Y]` over
the integers `k` with `a + k ≥ 0` and `b + k ≥ 0` of the sets of pointed homotopy classes of
pointed maps, along the reduced suspension of maps. -/
def StableMap (E F : FormalSuspension.{u}) : Type u :=
  Quot (StableMap.Rel E F)

/-- The stable maps are the arrows between the formal suspensions. -/
instance quiver : Quiver.{u} FormalSuspension.{u} where
  Hom := StableMap

namespace StableMap

variable {E F G : FormalSuspension.{u}}

/-- The stable map `(X, a) ⟶ (Y, b)` represented by a pointed map `Σ^p X ⟶ Σ^q Y`, where
`a - p = b - q`. -/
def of (p q : ℕ) (h : E.degree - p = F.degree - q)
    (f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space) : E ⟶ F :=
  Quot.mk _ ⟨⟨(p, q), h⟩, f⟩

/-- A pointed map and its reduced suspension represent the same stable map. -/
theorem mk_susp (a : Rep E F) : (Quot.mk _ a.susp : StableMap E F) = Quot.mk _ a :=
  (Quot.sound (r := Rel E F) (a := a) (b := a.susp) (Or.inr rfl)).symm

/-- A pointed map and its iterated reduced suspensions represent the same stable map. -/
theorem mk_iterate_susp (a : Rep E F) (n : ℕ) :
    (Quot.mk _ (Rep.susp^[n] a) : StableMap E F) = Quot.mk _ a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (mk_susp _).trans ih

namespace Rep

/-- The composite depends only on the two maps. -/
theorem comp_congr {a a' : Rep E F} {b b' : Rep F G} (ha : a = a') (hb : b = b')
    (h : a.1.1.2 = b.1.1.1) (h' : a'.1.1.2 = b'.1.1.1) : comp a b h = comp a' b' h' := by
  subst ha hb
  rfl

/-- The composite of the suspensions is the suspension of the composite. -/
theorem comp_susp_susp (a : Rep E F) (b : Rep F G) (h : a.1.1.2 = b.1.1.1)
    (h' : a.susp.1.1.2 = b.susp.1.1.1) : comp a.susp b.susp h' = (comp a b h).susp := by
  obtain ⟨⟨⟨p, q⟩, ha⟩, f⟩ := a
  obtain ⟨⟨⟨q', r⟩, hb⟩, g⟩ := b
  change q = q' at h
  subst h
  refine congrArg (Sigma.mk _) ?_
  change suspension.map f ≫ eqToHom _ ≫ suspension.map g = suspension.map (f ≫ eqToHom _ ≫ g)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map]

/-- The composite of the iterated suspensions is the iterated suspension of the composite. -/
theorem comp_iterate_susp (a : Rep E F) (b : Rep F G) (h : a.1.1.2 = b.1.1.1) (n : ℕ)
    (h' : (susp^[n] a).1.1.2 = (susp^[n] b).1.1.1) :
    comp (susp^[n] a) (susp^[n] b) h' = susp^[n] (comp a b h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h'' : (susp^[n] a).1.1.2 = (susp^[n] b).1.1.1 := by
      rw [iterate_susp_fst, iterate_susp_fst]
      exact congrArg (· + n) h
    exact ((comp_congr (Function.iterate_succ_apply' susp n a)
      (Function.iterate_succ_apply' susp n b) h' (congrArg (· + 1) h'')).trans
        (comp_susp_susp _ _ h'' _)).trans ((congrArg susp (ih h'')).trans
          (Function.iterate_succ_apply' susp n _).symm)

/-- The two maps suspended to the first common stage have the same stage. -/
theorem iterate_susp_stage_eq (a : Rep E F) (b : Rep F G) :
    (susp^[b.1.1.1 - a.1.1.2] a).1.1.2 = (susp^[a.1.1.2 - b.1.1.1] b).1.1.1 := by
  rw [iterate_susp_fst, iterate_susp_fst]
  change a.1.1.2 + (b.1.1.1 - a.1.1.2) = b.1.1.1 + (a.1.1.2 - b.1.1.1)
  omega

end Rep

/-- The composites of two maps at the common stages represent one stable map. -/
theorem mk_comp_iterate_susp (a : Rep E F) (b : Rep F G) (i j : ℕ)
    (h : (Rep.susp^[i] a).1.1.2 = (Rep.susp^[j] b).1.1.1) :
    (Quot.mk _ (Rep.comp (Rep.susp^[i] a) (Rep.susp^[j] b) h) : StableMap E G) =
      Quot.mk _ (Rep.comp (Rep.susp^[b.1.1.1 - a.1.1.2] a) (Rep.susp^[a.1.1.2 - b.1.1.1] b)
        (Rep.iterate_susp_stage_eq a b)) := by
  have h0 : a.1.1.2 + i = b.1.1.1 + j := by
    have h1 := h
    rw [Rep.iterate_susp_fst, Rep.iterate_susp_fst] at h1
    exact h1
  obtain ⟨t, hi, hj⟩ : ∃ t, i = t + (b.1.1.1 - a.1.1.2) ∧ j = t + (a.1.1.2 - b.1.1.1) :=
    ⟨i - (b.1.1.1 - a.1.1.2), by omega, by omega⟩
  subst hi hj
  have h2 : (Rep.susp^[t] (Rep.susp^[b.1.1.1 - a.1.1.2] a)).1.1.2 =
      (Rep.susp^[t] (Rep.susp^[a.1.1.2 - b.1.1.1] b)).1.1.1 := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact h
  rw [Rep.comp_congr (Function.iterate_add_apply Rep.susp t _ a)
    (Function.iterate_add_apply Rep.susp t _ b) h h2,
    Rep.comp_iterate_susp _ _ (Rep.iterate_susp_stage_eq a b) t h2]
  exact mk_iterate_susp _ t

/-- The iterated suspensions of homotopic maps are homotopic. -/
theorem Rep.Homotopic.iterate_susp {a a' : Rep E F} (h : a.Homotopic a') (n : ℕ) :
    (Rep.susp^[n] a).Homotopic (Rep.susp^[n] a') := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hg']
    exact ⟨suspension.map g, PointedTopCat.homotopic_suspension_map hg, rfl⟩

/-- The composites of homotopic maps with a map represent one stable map. -/
theorem mk_comp_eq_of_homotopic_left {a a' : Rep E F} (h : a.Homotopic a') (b : Rep F G)
    (hab : a.1.1.2 = b.1.1.1) (hab' : a'.1.1.2 = b.1.1.1) :
    (Quot.mk _ (Rep.comp a b hab) : StableMap E G) = Quot.mk _ (Rep.comp a' b hab') := by
  obtain ⟨g, hg, rfl⟩ := h
  exact Quot.sound (r := Rel E G) (Or.inl ⟨g ≫ eqToHom _ ≫ b.2, HomRel.comp_right _ hg, rfl⟩)

/-- The composites of a map with homotopic maps represent one stable map. -/
theorem mk_comp_eq_of_homotopic_right (a : Rep E F) {b b' : Rep F G} (h : b.Homotopic b')
    (hab : a.1.1.2 = b.1.1.1) (hab' : a.1.1.2 = b'.1.1.1) :
    (Quot.mk _ (Rep.comp a b hab) : StableMap E G) = Quot.mk _ (Rep.comp a b' hab') := by
  obtain ⟨g, hg, rfl⟩ := h
  exact Quot.sound (r := Rel E G) (Or.inl ⟨a.2 ≫ eqToHom _ ≫ g,
    HomRel.comp_left _ (HomRel.comp_left _ hg), rfl⟩)

/-- The composite of two maps suspended to their first common stage does not depend on the
first map among the maps that represent one stable map. -/
theorem mk_comp_eq_of_rel_left {a a' : Rep E F} (h : Rel E F a a') (b : Rep F G) :
    (Quot.mk _ (Rep.comp (Rep.susp^[b.1.1.1 - a.1.1.2] a) (Rep.susp^[a.1.1.2 - b.1.1.1] b)
      (Rep.iterate_susp_stage_eq a b)) : StableMap E G) =
      Quot.mk _ (Rep.comp (Rep.susp^[b.1.1.1 - a'.1.1.2] a') (Rep.susp^[a'.1.1.2 - b.1.1.1] b)
        (Rep.iterate_susp_stage_eq a' b)) := by
  obtain ⟨g, hg, rfl⟩ | rfl := h
  · exact mk_comp_eq_of_homotopic_left (Rep.Homotopic.iterate_susp ⟨g, hg, rfl⟩ _) _ _ _
  · have h1 : (Rep.susp^[b.1.1.1 - a.susp.1.1.2 + 1] a).1.1.2 =
        (Rep.susp^[a.susp.1.1.2 - b.1.1.1] b).1.1.1 := by
      rw [Function.iterate_succ_apply]
      exact Rep.iterate_susp_stage_eq a.susp b
    exact ((mk_comp_iterate_susp a b _ _ h1).symm.trans (congrArg (Quot.mk _)
      (Rep.comp_congr (Function.iterate_succ_apply Rep.susp _ a) rfl h1
        (Rep.iterate_susp_stage_eq a.susp b))))

/-- The composite of two maps suspended to their first common stage does not depend on the
second map among the maps that represent one stable map. -/
theorem mk_comp_eq_of_rel_right (a : Rep E F) {b b' : Rep F G} (h : Rel F G b b') :
    (Quot.mk _ (Rep.comp (Rep.susp^[b.1.1.1 - a.1.1.2] a) (Rep.susp^[a.1.1.2 - b.1.1.1] b)
      (Rep.iterate_susp_stage_eq a b)) : StableMap E G) =
      Quot.mk _ (Rep.comp (Rep.susp^[b'.1.1.1 - a.1.1.2] a) (Rep.susp^[a.1.1.2 - b'.1.1.1] b')
        (Rep.iterate_susp_stage_eq a b')) := by
  obtain ⟨g, hg, rfl⟩ | rfl := h
  · exact mk_comp_eq_of_homotopic_right _ (Rep.Homotopic.iterate_susp ⟨g, hg, rfl⟩ _) _ _
  · have h1 : (Rep.susp^[b.susp.1.1.1 - a.1.1.2] a).1.1.2 =
        (Rep.susp^[a.1.1.2 - b.susp.1.1.1 + 1] b).1.1.1 := by
      rw [Function.iterate_succ_apply]
      exact Rep.iterate_susp_stage_eq a b.susp
    exact ((mk_comp_iterate_susp a b _ _ h1).symm.trans (congrArg (Quot.mk _)
      (Rep.comp_congr rfl (Function.iterate_succ_apply Rep.susp _ b) h1
        (Rep.iterate_susp_stage_eq a b.susp))))

/-- The composite of two stable maps: pointed maps that represent them are suspended to their
first common stage and composed there. -/
def comp : (E ⟶ F) → (F ⟶ G) → (E ⟶ G) :=
  Quot.lift₂ (fun a b => Quot.mk _ (Rep.comp (Rep.susp^[b.1.1.1 - a.1.1.2] a)
      (Rep.susp^[a.1.1.2 - b.1.1.1] b) (Rep.iterate_susp_stage_eq a b)))
    (fun a _ _ h => mk_comp_eq_of_rel_right a h) (fun _ _ b h => mk_comp_eq_of_rel_left h b)

/-- Two maps at one stage are composed there. -/
theorem comp_mk_mk (a : Rep E F) (b : Rep F G) (h : a.1.1.2 = b.1.1.1) :
    comp (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ (Rep.comp a b h) :=
  (mk_comp_iterate_susp a b 0 0 h).symm

/-- Stable maps represented at one stage are composed by composing the pointed maps. -/
theorem comp_of_of (p q r : ℕ) (h : E.degree - p = F.degree - q)
    (h' : F.degree - q = G.degree - r)
    (f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space)
    (g : (iteratedSuspension q).obj F.space ⟶ (iteratedSuspension r).obj G.space) :
    comp (of p q h f) (of q r h' g) = of p r (h.trans h') (f ≫ g) :=
  (comp_mk_mk _ _ rfl).trans (congrArg (Quot.mk _)
    (congrArg (Sigma.mk _) (congrArg (f ≫ ·) (Category.id_comp g))))

/-- The identity maps of the suspensions of a space represent one stable map. -/
theorem of_id (E : FormalSuspension.{u}) (p : ℕ) :
    (of p p rfl (𝟙 ((iteratedSuspension p).obj E.space)) : E ⟶ E) =
      of 0 0 rfl (𝟙 E.space) := by
  have h : Rep.susp^[p] (⟨⟨(0, 0), rfl⟩, 𝟙 E.space⟩ : Rep E E) =
      ⟨⟨(p, p), rfl⟩, 𝟙 ((iteratedSuspension p).obj E.space)⟩ := by
    induction p with
    | zero => rfl
    | succ p ih =>
      exact (Function.iterate_succ_apply' Rep.susp p _).trans
        ((congrArg Rep.susp ih).trans (congrArg (Sigma.mk _) (suspension.map_id _)))
  exact (congrArg (Quot.mk _) h.symm).trans (mk_iterate_susp _ p)

/-- The stable map of the identity map is a left unit for the composition. -/
theorem id_comp (φ : E ⟶ F) : comp (of 0 0 rfl (𝟙 E.space)) φ = φ := by
  induction φ using Quot.ind with | mk b => ?_
  obtain ⟨⟨⟨q, r⟩, hb⟩, g⟩ := b
  rw [← of_id E q]
  exact (comp_of_of q q r rfl hb _ g).trans
    (congrArg (Quot.mk _) (congrArg (Sigma.mk _) (Category.id_comp g)))

/-- The stable map of the identity map is a right unit for the composition. -/
theorem comp_id (φ : E ⟶ F) : comp φ (of 0 0 rfl (𝟙 F.space)) = φ := by
  induction φ using Quot.ind with | mk a => ?_
  obtain ⟨⟨⟨p, q⟩, ha⟩, f⟩ := a
  rw [← of_id F q]
  exact (comp_of_of p q q ha rfl f _).trans
    (congrArg (Quot.mk _) (congrArg (Sigma.mk _) (Category.comp_id f)))

/-- The composition of maps at one stage is associative. -/
theorem Rep.comp_assoc {H : FormalSuspension.{u}} (a : Rep E F) (b : Rep F G) (c : Rep G H)
    (h : a.1.1.2 = b.1.1.1) (h' : b.1.1.2 = c.1.1.1) :
    Rep.comp (Rep.comp a b h) c h' = Rep.comp a (Rep.comp b c h') h :=
  congrArg (Sigma.mk _) (by
    change (a.2 ≫ eqToHom _ ≫ b.2) ≫ eqToHom _ ≫ c.2 = a.2 ≫ eqToHom _ ≫ b.2 ≫ eqToHom _ ≫ c.2
    simp only [Category.assoc])

/-- The composition of stable maps is associative. -/
theorem comp_assoc {H : FormalSuspension.{u}} (φ : E ⟶ F) (ψ : F ⟶ G) (χ : G ⟶ H) :
    comp (comp φ ψ) χ = comp φ (comp ψ χ) := by
  induction φ using Quot.ind with | mk a => ?_
  induction ψ using Quot.ind with | mk b => ?_
  induction χ using Quot.ind with | mk c => ?_
  obtain ⟨i, j, l, h1, h2⟩ :
      ∃ i j l, a.1.1.2 + i = b.1.1.1 + j ∧ b.1.1.2 + j = c.1.1.1 + l :=
    ⟨b.1.1.1 + (a.1.1.2 - b.1.1.1 + (c.1.1.1 - b.1.1.2)) - a.1.1.2,
      a.1.1.2 - b.1.1.1 + (c.1.1.1 - b.1.1.2),
      b.1.1.2 + (a.1.1.2 - b.1.1.1 + (c.1.1.1 - b.1.1.2)) - c.1.1.1, by omega, by omega⟩
  have e1 : (Rep.susp^[i] a).1.1.2 = (Rep.susp^[j] b).1.1.1 := by
    rw [Rep.iterate_susp_fst, Rep.iterate_susp_fst]
    exact h1
  have e2 : (Rep.susp^[j] b).1.1.2 = (Rep.susp^[l] c).1.1.1 := by
    rw [Rep.iterate_susp_fst, Rep.iterate_susp_fst]
    exact h2
  rw [← mk_iterate_susp a i, ← mk_iterate_susp b j, ← mk_iterate_susp c l,
    comp_mk_mk _ _ e1, comp_mk_mk _ _ e2, comp_mk_mk (Rep.comp _ _ e1) _ e2,
    comp_mk_mk _ (Rep.comp _ _ e2) e1, Rep.comp_assoc]

end StableMap

/-- The category of formal suspensions and stable maps: a morphism `(X, a) ⟶ (Y, b)` is a
stable map, an element of `colim_k [Σ^(a + k) X, Σ^(b + k) Y]`; the identity is the stable map
of the identity map, and stable maps are composed at a common stage. -/
instance category : Category.{u} FormalSuspension.{u} where
  id E := StableMap.of 0 0 rfl (𝟙 E.space)
  comp := StableMap.comp
  id_comp := StableMap.id_comp
  comp_id := StableMap.comp_id
  assoc := StableMap.comp_assoc

/-- The formal suspension `(X, n)` is *finite*: the space `X` is a Hausdorff space which has
the structure of a finite CW complex. -/
def IsFinite (E : FormalSuspension.{u}) : Prop :=
  T2Space E.space.right ∧ ∃ _ : Topology.CWComplex (Set.univ : Set E.space.right),
    Topology.RelCWComplex.Finite (Set.univ : Set E.space.right)

end FormalSuspension

/-- The *Spanier–Whitehead category*, the homotopy category of finite spectra.  Its objects are
the formal suspensions `(X, n)` of the pointed spaces `X` which have the structure of a finite
CW complex, with `n` an integer.  Its morphisms `(X, a) ⟶ (Y, b)` are the stable maps, the
elements of `colim_k [Σ^(a + k) X, Σ^(b + k) Y]`: the colimit over the integers `k` with
`a + k ≥ 0` and `b + k ≥ 0` of the sets of pointed homotopy classes of pointed maps between the
reduced suspensions, along the suspension of maps.  Two stable maps are composed by suspending
pointed maps that represent them to a common stage and composing these there.

See more: lurie-ha p.131
See more: lurie-ha p.132
See more: schwede-symmetric-spectra p.290; schwede-symmetric-spectra p.290
Convention: the stage `k` is kept as the pair of the natural numbers `p = a + k` and `q = b + k`, so that a stable map is represented by a pointed map `Σ^p X ⟶ Σ^q Y` with `a - p = b - q`; the base point of `X` need not be a cell. -/
abbrev FiniteSpectrum :=
  ObjectProperty.FullSubcategory fun E : FormalSuspension.{u} => E.IsFinite

end Topology

/-
Tests for the map of a dotted annulus.
-/
import Canon.Lemmas.KhovanovStudies.EmptyLink.Value
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.SignedBasis
import Canon.Lemmas.FurtherNotions.Models.Shapes.BornBraid
import Canon.Lemmas.FurtherNotions.Models.Shapes.PointDot
import Canon.Lemmas.StatementNotions.PairInsertion.Basic
import Canon.Lemmas.StatementNotions.PairInsertion.Colours
import Canon.Lemmas.StatementNotions.PairInsertion.RankOne
import Canon.Lemmas.StatementNotions.StrandPermutation.ExactlyOne
import Canon.Models.FurtherNotions.DotOnParallel
import Canon.Models.FurtherNotions.FoamAlgebra.UnlinkValues
import Canon.Models.StatementNotions.ParallelBasis
import Canon.Models.StatementNotions.Shapes.DottedAnnuli
import Canon.StatementNotions.PairInsertion

/-!
# Tests for the map of a dotted annulus

* Every dotted annulus induces maps that raise the quantum degree by `2 (N - 1)`, and exactly one
  family of them.
* On `gl₂` homology all dotted annuli born along one component induce the same maps.
* On `gl₂` homology the maps of dotted annuli along two components commute.
* On `gl₂` homology the permutations of the parallels pass through the maps of dotted annuli, so
  these descend to the symmetrised homology.
* For the unknot with framing `0` the cables are unlinks, whose homology has a basis of discs with
  and without a dot.  A dotted annulus adds two discs with dots, and the permutations of the
  parallels permute the discs.
* In the theory with rank one in every bidegree the map of every dotted annulus is the identity of
  the ring; zero is not one.
* In the theory of colourings the two new parallels get one colour, with weights whose sum is `1`.
* The dot has to lie on the annulus: with the dot on an old parallel the maps are others.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open Metric Lasagna Lasagna.ShiftedTheory

namespace StatementNotions.PairInsertionSanity

open IsPairInsertion

universe v w

attribute [local instance] optionOrder

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {R : Type w} [CommRing R] {N : ℕ}
  {A : Theory.{v} R N}

/-- **The degree.**  The map of an annulus with `N - 1` dots raises the quantum degree by
`2 (N - 1)`. -/
theorem degree_eq {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T c)
      (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1))} (hE : E.IsDottedAnnulus T i)
    (d : ℤ × ℤ) :
    (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d) =
      d + (0, 2 * ((N : ℤ) - 1)) :=
  degree_dottedAnnulus hE d

/-- **Every dotted annulus has exactly one map.** -/
theorem existsUnique_map
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T c)
      (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1))}
    {x : A.space roundUnknot (0, (N : ℤ) - 1)} (h : A.IsDot x ∧ E.IsDottedAnnulus T i) :
    ∃! φ : ∀ d : ℤ × ℤ, A.space (cable T c) d →ₗ[R]
        A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2 * ((N : ℤ) - 1))),
      ∀ d (v : A.space (cable T c) d),
        DirectSum.of (fun p => A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p)
            (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
            (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
              fun b => match b with
              | none => x
              | some () => v) =
          DirectSum.of (fun p => A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p)
            (d + (0, 2 * ((N : ℤ) - 1))) (φ d v) := by
  obtain ⟨φ, -, hφ⟩ := exists_inTheory h
  exact ⟨φ, hφ, fun ψ hψ => funext fun d => LinearMap.ext fun v =>
    DirectSum.of_injective (β := fun p => A.space (cable T (c.1 + Pi.single i 1,
      c.2 + Pi.single i 1)) p) _ ((hψ d v).symm.trans (hφ d v))⟩

/-- There are maps exactly where there is a dot: every cable has annuli. -/
theorem exists_inTheory_iff : (∃ φ, InTheory A T (c := c) i φ) ↔ ∃ x, A.IsDot x := by
  refine ⟨fun ⟨_, _, x, h, _⟩ => ⟨x, h.1⟩, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T c i
  exact (exists_inTheory ⟨hx, hE⟩).imp fun _ h => h.1

/-- **Example.**  In the theory with rank one in every bidegree the map of the dotted annulus is the
identity of the ring, and zero is not. -/
theorem inTheory_shiftedTheory_iff {R : Type} [CommRing R]
    {φ : ∀ d : ℤ × ℤ, (shiftedTheory R N).space (cable T c) d →ₗ[R] (shiftedTheory R N).space
      (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2 * ((N : ℤ) - 1)))} :
    InTheory (shiftedTheory R N) T i φ ↔ ∀ d v, (show R from φ d v) = (show R from v) := by
  have key : ∀ {ψ}, InTheory (shiftedTheory R N) T (c := c) i ψ →
      ∀ d v, (show R from ψ d v) = (show R from v) := by
    rintro ψ ⟨E, x, hx, hψ⟩ d v
    exact (eq_of_of_eq R (hψ d v)).1.symm.trans ((evaluate_option E x v).trans
      ((congrArg (· * (show R from v)) (isDot_iff.1 hx.1)).trans (one_mul _)))
  refine ⟨key, fun h => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_inTheory_iff.2 ⟨(1 : R), isDot_iff.2 rfl⟩
  have e : φ = ψ := funext fun d => LinearMap.ext fun v => (h d v).trans (key hψ d v).symm
  exact e ▸ hψ

/-- In a lasagna algebra with exactly one dot all dotted annuli born along the `i`-th component
induce the same maps, and there are such annuli. -/
theorem existsUnique_inTheory {R : Type} [CommRing R] {A : Theory.{0} R N} (hA : ∃! x, A.IsDot x)
    (T : Knot.Tube L) (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃! φ, InTheory A T (c := c) i φ := by
  refine existsUnique_of_exists_of_unique ?_ fun φ ψ ⟨E, x, hx, hE⟩ ⟨F, y, hy, hF⟩ => ?_
  · exact exists_inTheory_iff.2 hA.exists
  · obtain rfl := hA.unique hx.1 hy.1
    have key : A.dotMap E x = A.dotMap F x :=
      (A.dotMap_eq_strandDot_comp_bareMap hx.2 (by simp) x).trans
        (A.dotMap_eq_strandDot_comp_bareMap hy.2 (by simp) x).symm
    refine funext fun d => LinearMap.ext fun v => DirectSum.of_injective (β := fun p =>
      A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p) _
        ((hE d v).symm.trans (Eq.trans ?_ (hF d v)))
    have h := LinearMap.congr_fun key (DirectSum.of (fun q => A.space (cable T c) q) d v)
    rwa [Theory.dotMap_of, Theory.dotMap_of] at h

/-- Functorial `gl_N` homology over a field has exactly one class of `N - 1` dots on the unknot. -/
theorem existsUnique_isDot {k : Type} [Field k] {A : Theory.{0} k N} (hN : 0 < N)
    (hA : FoamCat.IsFoamKhRAlgebra A) : ∃! x, A.IsDot x := by
  obtain ⟨⟨x, hx, hspan⟩, -⟩ := Theory.exists_isDot_and_spans_of_isFoamKhRAlgebra hN hA
  refine ⟨x, hx, fun y hy => ?_⟩
  obtain ⟨c, hc⟩ := (hspan _ y).resolve_left fun h => lt_irrefl _ h.2
  have hyx : y = c • x := DirectSum.of_injective (β := fun q => A.space roundUnknot q) _
    (hc.trans (DirectSum.of_smul k (M := fun q => A.space roundUnknot q) _ c x).symm)
  obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
  have hu : A.unitClass ≠ 0 := by
    have h := KhovanovStudies.EmptyLink.finrank_space hA (0, 0)
    rw [if_pos rfl] at h
    have := Module.nontrivial_of_finrank_pos (R := k) (h.symm ▸ one_pos)
    obtain ⟨z, hz⟩ := exists_ne (0 : A.space emptySphereLink (0, 0))
    exact A.unitClass_ne_zero hz
  have hx' : DirectSum.of (fun p => A.space emptySphereLink p) _ (A.evaluate E (fun _ => _)
      fun _ => x) = A.unitClass := hx E hE Diagram.noBalls Diagram.noBalls_carrier
  have hy' : DirectSum.of (fun p => A.space emptySphereLink p) _ (A.evaluate E (fun _ => _)
      fun _ => y) = A.unitClass := hy E hE Diagram.noBalls Diagram.noBalls_carrier
  have hlin := (A.evaluate E fun _ => (0, (N : ℤ) - 1)).map_smul_univ (fun _ => c) fun _ => x
  rw [Fintype.prod_unique] at hlin
  rw [hyx, hlin, DirectSum.of_smul, hx'] at hy'
  obtain rfl : c = 1 := smul_left_injective k hu (hy'.trans (one_smul k _).symm)
  rw [hyx, one_smul]

/-- **Exactly one map.**  On `gl₂` homology all dotted annuli born along the `i`-th component induce
the same maps, whatever the annulus and its dot, and there are such annuli. -/
theorem existsUnique_isPairInsertion {k : Type} [Field k]
    (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : ∃! φ, IsPairInsertion K T (c := c) i φ :=
  existsUnique_inTheory (existsUnique_isDot two_pos K.2) T c i

section Colours

open FloerLinks FloerLinks.ColouringTheory

variable {C R : Type} [Fintype C] [DecidableEq C] [CommRing R]

/-- **Example.**  In the theory of colourings a dotted annulus gives the two new parallels one
colour `y`, with a weight `x y`.  All weights with the sum `1` occur. -/
theorem exists_inTheory_colouringTheory {x : C → R} (hx : ∑ y, x y = 1) :
    ∃ φ, InTheory (colouringTheory C R) T (c := c) i φ ∧
      ∀ d v e, values C R (cable T (addPair c i)) _ (φ d v) e =
        if colours T e (Strand.born c i true) = colours T e (Strand.born c i false) then
          x (colours T e (Strand.born c i true)) *
            values C R _ d v ((colours T).symm fun a => colours T e (Strand.old i a)) else 0 := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T c i
  obtain ⟨p₀, hp₀⟩ := isPreconnected_roundUnknot.2
  let y : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1) := fun c =>
    ConstantTheory.scalar R _ (x (c ⟨p₀, hp₀⟩))
  have hy : ∀ z, values C R roundUnknot _ y (LocallyConstant.const _ z) = x z := fun z =>
    ConstantTheory.coefficient_scalar R (x z)
  obtain ⟨φ, hφ, h⟩ := exists_inTheory (T := T) (c := c)
    ⟨ColouringTheory.isDot_iff.2 ((Finset.sum_congr rfl fun z _ => hy z).trans hx), hE⟩
  exact ⟨φ, hφ, fun d v e => (values_dottedAnnulus hE (h d v) e).trans (by rw [hy])⟩

/-- There are no others: the weights of every dotted annulus have the sum `1`. -/
theorem exists_weights_of_inTheory {φ : ∀ d, (colouringTheory C R).space (cable T c) d →ₗ[R]
      (colouringTheory C R).space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1))
        (d + (0, 2 * (((1 : ℕ) : ℤ) - 1)))} (hφ : InTheory (colouringTheory C R) T i φ) :
    ∃ x : C → R, ∑ y, x y = 1 ∧ ∀ d v e, values C R (cable T (addPair c i)) _ (φ d v) e =
      if colours T e (Strand.born c i true) = colours T e (Strand.born c i false) then
        x (colours T e (Strand.born c i true)) *
          values C R _ d v ((colours T).symm fun a => colours T e (Strand.old i a)) else 0 := by
  obtain ⟨E, x, hx, h⟩ := hφ
  exact ⟨fun y => values C R roundUnknot _ x (LocallyConstant.const _ y),
    ColouringTheory.isDot_iff.1 hx.1, fun d v e => values_dottedAnnulus hx.2 (h d v) e⟩

end Colours

end StatementNotions.PairInsertionSanity

namespace Supplements.PairInsertionSanity

open StatementNotions StatementNotions.PairInsertionSanity

section Link

variable {k : Type} [Field k] (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
  (c : (Fin m → ℕ) × (Fin m → ℕ))

/-- The homology of a cable, all bidegrees together. -/
abbrev Homology : Type := ⨁ d, K.1.space (cable T c) d

/-- The classes of bidegree `d` in the homology of a cable. -/
abbrev incl (d : ℤ × ℤ) : K.1.space (cable T c) d →+ Homology K T c :=
  DirectSum.of (fun d => K.1.space (cable T c) d) d

/-- Maps, one for every bidegree, from the homology of a cable to that of the cable with a further
pair of opposite parallels of the `i`-th component, which raise the quantum degree by `2`. -/
abbrev Maps (i : Fin m) : Type :=
  ∀ d : ℤ × ℤ, K.1.space (cable T c) d →ₗ[k]
    K.1.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2))

variable {K T c}

/-- **Annuli along two components commute.**  So the maps of the cabling directed system do not
depend on the order in which pairs of parallels are added. -/
theorem isPairInsertion_comm {i j : Fin m} {φ : Maps K T c i} {χ : Maps K T (addPair c i) j}
    {φ' : Maps K T c j} {χ' : Maps K T (addPair c j) i} (hφ : IsPairInsertion K T i φ)
    (hχ : IsPairInsertion K T j χ) (hφ' : IsPairInsertion K T j φ')
    (hχ' : IsPairInsertion K T i χ') (d : ℤ × ℤ) (v : K.1.space (cable T c) d) :
    (⟨(addPair (addPair c i) j, d + (0, 2) + (0, 2)), χ _ (φ d v)⟩ :
        Σ q : ((Fin m → ℕ) × (Fin m → ℕ)) × ℤ × ℤ, K.1.space (cable T q.1) q.2) =
      ⟨(addPair (addPair c j) i, d + (0, 2) + (0, 2)), χ' _ (φ' d v)⟩ := by
  rcases eq_or_ne i j with rfl | hij
  · obtain rfl := (existsUnique_isPairInsertion K T c i).unique hφ hφ'
    obtain rfl := (existsUnique_isPairInsertion K T (addPair c i) i).unique hχ hχ'
    rfl
  obtain ⟨x, -, hx⟩ := existsUnique_isDot two_pos K.2
  -- the annulus is born without a dot and then gets one
  have key : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)} {i φ}, IsPairInsertion K T (c := c) i φ → ∀ d v,
      DirectSum.of (fun p => K.1.space (cable T (addPair c i)) p) (d + (0, 2)) (φ d v) =
        K.1.strandDot T (Strand.newPos c i) x
          (K.1.bareMap T c i (DirectSum.of (fun p => K.1.space (cable T c) p) d v)) := by
    rintro c i φ ⟨E, y, hE, hφ⟩ d v
    obtain rfl := hx y hE.1
    exact (hφ d v).symm.trans ((Theory.dotMap_of K.1 E y d v).symm.trans (LinearMap.congr_fun
      (K.1.dotMap_eq_strandDot_comp_bareMap hE.2 (by simp) y) _))
  have key₂ : ∀ {i j φ χ}, IsPairInsertion K T (c := c) i φ →
      IsPairInsertion K T (c := addPair c i) j χ →
      DirectSum.of (fun p => K.1.space (cable T (addPair (addPair c i) j)) p)
          (d + (0, 2) + (0, 2)) (χ _ (φ d v)) =
        K.1.strandDot T (Strand.newPos (addPair c i) j) x (K.1.bareMap T (addPair c i) j
          (K.1.strandDot T (Strand.newPos c i) x
            (K.1.bareMap T c i (DirectSum.of (fun p => K.1.space (cable T c) p) d v)))) :=
    fun hφ hχ => (key hχ _ _).trans (congrArg (fun w => K.1.strandDot T _ x (K.1.bareMap T _ _ w))
      (key hφ d v))
  have inj : ∀ {c c' : (Fin m → ℕ) × (Fin m → ℕ)} {p : ℤ × ℤ} {v : K.1.space (cable T c) p}
      {w : K.1.space (cable T c') p}, (⟨c, DirectSum.of (fun p => K.1.space (cable T c) p) p v⟩ :
        Σ c, ⨁ p, K.1.space (cable T c) p) = ⟨c', DirectSum.of _ p w⟩ →
      (⟨(c, p), v⟩ : Σ q : ((Fin m → ℕ) × (Fin m → ℕ)) × ℤ × ℤ, K.1.space (cable T q.1) q.2) =
        ⟨(c', p), w⟩ := fun {c c' p v w} h => by
    obtain rfl : c = c' := congrArg Sigma.fst h
    exact congrArg _ (DirectSum.of_injective p (eq_of_heq (Sigma.mk.inj h).2))
  let all (c) (w : ⨁ p, K.1.space (cable T c) p) : Σ c, ⨁ p, K.1.space (cable T c) p := ⟨c, w⟩
  exact inj ((congrArg (all _) (key₂ hφ hχ)).trans
    ((K.1.strandDot_bareMap_comm T Even.zero x hij c _).symm.trans
      (congrArg (all _) (key₂ hφ' hχ')).symm))

/-- **Permutations pass through dotted annuli.**  A permutation of the parallels that keeps their
directions may act before a pair of parallels is born or after its birth, the new pair at rest.  So
the map of a dotted annulus descends to the symmetrised homology. -/
theorem exists_isStrandPermutation_comp {i : Fin m} {φ : Maps K T c i}
    (hφ : IsPairInsertion K T i φ) (σ : CablePerm c) :
    ∃ f f', IsStrandPermutation K T (fun j => (σ j).1.sumCongr (σ j).2) f ∧
      IsStrandPermutation K T (fun j => (σ.withPair i j).1.sumCongr (σ.withPair i j).2) f' ∧
      ∀ d v, φ d (f d v) = f' (d + (0, 2)) (φ d v) := by
  obtain ⟨D, x, hD, hφ⟩ := hφ
  obtain ⟨b, E, b', E', rfl, hb', hE, hE', h⟩ := K.1.exists_braid_strandDot_bareMap T c i σ
  obtain ⟨f, hf⟩ := exists_actsBy K.1 E fun d => by
    simp [Surface.degree, hE.eulerCharacteristic_eq, Prod.mk_zero_zero]
  obtain ⟨f', hf'⟩ := exists_actsBy K.1 E' fun d => by
    simp [Surface.degree, hE'.eulerCharacteristic_eq, Prod.mk_zero_zero]
  have key : ∀ d v,
      DirectSum.of (fun p => K.1.space (cable T (addPair c i)) p) (d + (0, 2)) (φ d v) =
        K.1.strandDot T (Strand.newPos c i) x
          (K.1.bareMap T c i (DirectSum.of (fun p => K.1.space (cable T c) p) d v)) := fun d v =>
    (hφ d v).symm.trans ((Theory.dotMap_of K.1 D x d v).symm.trans (LinearMap.congr_fun
      (K.1.dotMap_eq_strandDot_comp_bareMap hD.2 Even.zero x) _))
  refine ⟨f, f', .braid hE hf, hb' ▸ .braid hE' hf', fun d v => DirectSum.of_injective
    (β := fun p => K.1.space (cable T (addPair c i)) p) (d + (0, 2)) ?_⟩
  rw [key, ← hf, ← Theory.totalMap_of, h Even.zero, ← key]
  exact (K.1.totalMap_of E' _ _).trans (hf' _ _)

end Link

section Unknot

variable {k : Type} [Field k] [CharZero k] (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A})

/-- The standard tube of the great circle, which has the framing `0`:
`(t, z) ↦ (e^{it}, z) / √(1 + |z|²)`. -/
def IsStandardTube (T : Knot.Tube Knot.SphereTube.greatCircle) : Prop :=
  ∀ t z, (T 0 (t, z)).1 = (√(1 + ‖z‖ ^ 2))⁻¹ • !₂[Real.cos t, Real.sin t, z.re, z.im]

/-- The bidegree of parallel discs, those in `u` without a dot and the others with one. -/
def discDegree {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)} (u : Finset (Strand c)) : ℤ × ℤ :=
  (0, Fintype.card (Strand c) - 2 * u.card)

/-- **Values.**  The cables of the unknot with framing `0` are unlinks.  Their homology has bases
with the bidegrees of parallel discs, those in `u` without a dot and the others with one.  A dotted
annulus adds two discs with dots, and all permutations of the parallels permute the discs, whatever
their directions. -/
theorem exists_basis_unknot : ∃ T, IsStandardTube T ∧
    ∃ w : ∀ c, Module.Basis (Finset (Strand c)) k (Homology K T c), ∀ c,
      (∀ u, w c u ∈ (incl K T c (discDegree u)).range) ∧
      (∀ φ : Maps K T c 0, IsPairInsertion K T 0 φ → ∀ u d v, w c u = incl K T c d v →
        incl K T (addPair c 0) (d + (0, 2)) (φ d v) =
          w (addPair c 0) (u.map ⟨Strand.old 0, Strand.old_injective⟩)) ∧
      ∀ σ f, IsStrandPermutation K T (c := c) σ f → ∀ u,
        DirectSum.lmap f (w c u) = w c (u.map (Equiv.sigmaCongrRight σ).toEmbedding) := by
  refine ⟨Knot.SphereTube.tube 0, fun t z => ?_, ?_⟩
  · show Knot.SphereTube.tubeFun 0 (t, z) = _
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.twist, Knot.SphereTube.rho]
  obtain ⟨w, hd, hb, he, ha⟩ := FurtherNotions.exists_discBasis K.2.hasUnlinkValues
  obtain ⟨b, hb, hP, hQ⟩ := exists_dotBasis (fun c => w c) (fun c => (w c).linearIndependent)
    (fun c => (w c).span_eq.ge) hd hb (fun c => he c) fun c => by
      obtain ⟨μ, hμ, h⟩ := ha c 0
      exact ⟨Units.mk0 μ hμ, fun E x hE s d v hv =>
        ((congrArg (K.1.dotMap E x) hv).trans (Theory.dotMap_of ..)).symm.trans (h E x hE s)⟩
  exact ⟨b, fun c => ⟨fun u => (hb c u).imp fun _ h => h.symm, hQ c, hP c⟩⟩

/-- **The value on the empty link.**  The unknot with framing `0` has the cable without parallels,
the empty link, whose homology is a line in bidegree `(0, 0)`, and the cable with one pair of
opposite parallels, the unlink of two components.  The dotted annulus takes this line onto the part
of bidegree `(0, 2)` of the homology of the unlink, the line of `x ⊗ x`. -/
theorem exists_bijective_unknot : ∃ T, IsStandardTube T ∧
    Module.finrank k (K.1.space (cable T (0, 0)) 0) = 1 ∧
    ∀ φ : Maps K T (0, 0) 0, IsPairInsertion K T 0 φ → Function.Bijective (φ 0) := by
  obtain ⟨T, hT, w, hw⟩ := exists_basis_unknot K
  have h0 : IsEmpty (Strand ((0, 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ))) :=
    ⟨fun a => a.2.elim Fin.elim0 Fin.elim0⟩
  have hc : cable T (0, 0) = emptySphereLink := OrientedFramedLink.ext
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
  refine ⟨T, hT, ?_, fun φ hφ => ?_⟩
  · rw [hc]
    exact (KhovanovStudies.EmptyLink.finrank_space K.2 (0, 0)).trans (if_pos rfl)
  obtain ⟨v₀, hv₀⟩ : w (0, 0) ∅ ∈ (incl K T (0, 0) 0).range := by
    have h := (hw (0, 0)).1 ∅
    rwa [show discDegree (∅ : Finset (Strand ((0, 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)))) = 0 by
      simp [discDegree]] at h
  have h1 : incl K T (addPair (0, 0) 0) (0 + (0, 2)) (φ 0 v₀) = w _ ∅ :=
    (hw (0, 0)).2.1 φ hφ ∅ 0 v₀ hv₀.symm
  have hv : ∀ v, ∃ a : k, v = a • v₀ := fun v => by
    refine ⟨(w (0, 0)).repr (incl K T (0, 0) 0 v) ∅,
      DirectSum.of_injective (β := fun d => K.1.space (cable T (0, 0)) d) 0 ?_⟩
    rw [DirectSum.of_smul, hv₀]
    exact ((w (0, 0)).sum_repr _).symm.trans (Fintype.sum_unique _)
  have hy : ∀ y, ∃ a : k, y = a • φ 0 v₀ := fun y => by
    let H (d : ℤ × ℤ) := K.1.space (cable T (addPair (0, 0) 0)) d
    refine ⟨(w _).repr (DirectSum.of (H ·) (0 + (0, 2)) y) ∅, ?_⟩
    let D := DirectSum.component k (ℤ × ℤ) (H ·) (0 + (0, 2))
    have hD : ∀ z, D (DirectSum.of (H ·) (0 + (0, 2)) z) = z := fun z =>
      DirectSum.of_eq_same (β := (H ·)) (0 + (0, 2)) z
    refine (hD y).symm.trans ((congrArg D ((w _).sum_repr _).symm).trans ((map_sum D _ _).trans
      ((Finset.sum_eq_single ∅ (fun u _ hu => ?_) (by simp)).trans
        ((map_smul D _ _).trans (congrArg _ ((congrArg D h1.symm).trans (hD _)))))))
    obtain ⟨z, hz⟩ := (hw (addPair (0, 0) 0)).1 u
    refine (map_smul D _ _).trans (smul_eq_zero_of_right _ ((congrArg D hz.symm).trans
      (DirectSum.of_eq_of_ne (β := (H ·)) _ _ z fun h => hu (Finset.card_eq_zero.1 ?_))))
    have h2 : (2 : ℤ) = 2 - 2 * u.card := by simpa [discDegree, addPair] using congrArg Prod.snd h
    omega
  refine ⟨(injective_iff_map_eq_zero (φ 0)).2 fun v h => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := hv v
    rw [map_smul, smul_eq_zero] at h
    exact h.elim (fun h => by rw [h, zero_smul]) fun h =>
      absurd (h1.symm.trans ((congrArg _ h).trans (map_zero _))) ((w _).ne_zero _)
  · obtain ⟨a, rfl⟩ := hy y
    exact ⟨a • v₀, map_smul _ _ _⟩

end Unknot

section Colours

open FloerLinks FloerLinks.ColouringTheory IsPairInsertion

attribute [local instance] optionOrder

/-- In the theory of colourings with two colours a diagram `E`, with a dot in its first ball, acts
by the maps `φ`. -/
def ActsWithDot {S S' : SphereLink}
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => S) S')
    (φ : ∀ d, (colouringTheory Bool ℚ).space S d →ₗ[ℚ]
      (colouringTheory Bool ℚ).space S' (d + (0, 2 * (((1 : ℕ) : ℤ) - 1)))) : Prop :=
  ∃ x, (colouringTheory Bool ℚ).IsDot x ∧ ∀ d v,
    DirectSum.of (fun p => (colouringTheory Bool ℚ).space S' p)
        (E.surface.degree 1 fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
        ((colouringTheory Bool ℚ).evaluate E
          (fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) =
      DirectSum.of (fun p => (colouringTheory Bool ℚ).space S' p)
        (d + (0, 2 * (((1 : ℕ) : ℤ) - 1))) (φ d v)

/-- **The dot has to lie on the annulus.**  If an old parallel `a` carries it instead, then the maps
of the surface are no maps of a dotted annulus. -/
theorem exists_dotOnParallel_not_inTheory {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {c : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m) (a : Strand c) :
    ∃ E φ, (∀ p ∈ flatDisc, ∃ t : ℝ, ∃ ρ ∈ Set.Icc (1 / 2 : ℝ) 1,
        (E.ball none).toFun p = ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4))) ∧
      ActsWithDot E φ ∧ ¬ InTheory (colouringTheory Bool ℚ) T (c := c) i φ := by
  obtain ⟨E, hdot, hE⟩ := exists_dotOnParallel T i a
  obtain ⟨p₀, hp₀⟩ := isPreconnected_roundUnknot.2
  let x : (colouringTheory Bool ℚ).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1) := fun c =>
    ConstantTheory.scalar ℚ _ (if c ⟨p₀, hp₀⟩ then 1 else 0)
  have hx : ∀ z, values Bool ℚ roundUnknot _ x (LocallyConstant.const _ z) = if z then 1 else 0 :=
    fun z => ConstantTheory.coefficient_scalar ℚ _
  let v : (colouringTheory Bool ℚ).space (cable T c) 0 := fun _ => ConstantTheory.scalar ℚ 0 1
  have hv : ∀ z, values Bool ℚ (cable T c) 0 v z = 1 :=
    fun z => ConstantTheory.coefficient_scalar ℚ _
  obtain ⟨φ, hφ⟩ := exists_maps (colouringTheory Bool ℚ) E x
    (s := fun d => d + (0, 2 * (((1 : ℕ) : ℤ) - 1))) fun d => by
      rw [ConstantTheory.degree_one, Fintype.sum_option, Fintype.sum_unique]
      exact add_comm _ _
  refine ⟨E, φ, fun p hp => hdot ⟨p, hp, rfl⟩, ⟨x, isDot_iff.2 ((Finset.sum_congr rfl fun z _ =>
    hx z).trans (by simp)), hφ⟩, fun h => ?_⟩
  -- the weight of a colour would not depend on the colour of the old parallel
  obtain ⟨w, -, hw⟩ := exists_weights_of_inTheory h
  have key : ∀ e, values Bool ℚ (cable T (addPair c i)) _ (φ 0 v) e =
      (extensions E e).card * if colours T e (Strand.old i a) then 1 else 0 := fun e => by
    refine ((congrFun ((values_eq_of_of_eq (hφ 0 v)).symm.trans
      (values_evaluation E _ _)) e).trans (Finset.sum_congr rfl fun f hf => ?_)).trans
        ((Finset.sum_const _).trans (nsmul_eq_mul _ _))
    rw [Fintype.prod_option, Fintype.prod_unique, hE, (mem_extensions E).1 hf]
    exact (congrArg₂ (· * ·) (hx _) (hv _)).trans (mul_one _)
  let e (b : Bool) : LocallyConstant (cable T (addPair c i)).carrier Bool :=
    (colours T).symm fun s => if s = Strand.old i a then b else true
  have he : ∀ b, values Bool ℚ (cable T (addPair c i)) _ (φ 0 v) (e b) = w true := fun b => by
    refine (hw 0 v (e b)).trans ?_
    simp only [e, Equiv.apply_symm_apply, hv, mul_one]
    simp [(Strand.old_ne_born a _).symm]
  have h0 := (he false).symm.trans (key _)
  have h1 := (he true).symm.trans (key _)
  simp only [e, Equiv.apply_symm_apply, if_true, if_false, mul_one, Bool.false_eq_true,
    mul_zero] at h0 h1
  have hne : LocallyConstant.const _ true ∈ extensions E (e true) :=
    (mem_extensions E).2 ((colours T).eq_symm_apply.2 (funext fun s => (ite_self _).symm))
  exact Finset.card_ne_zero_of_mem hne (Nat.cast_eq_zero.1 (h1.symm.trans h0))

end Colours

end Supplements.PairInsertionSanity

end

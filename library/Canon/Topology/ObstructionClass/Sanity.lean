import Canon.Bordism.FundamentalClass.Sanity
import Canon.Lemmas.Manifold.FlatTorusBundle
import Canon.Lemmas.Topology.ObstructionClass
import Canon.Topology.ObstructionClass
import Canon.Topology.UniversalPrincipalBundle.Sanity

/-!
# Tests of the obstruction class of a principal bundle

General properties, for a universal principal bundle `π : EG → BG` of a topological group and a
closed oriented manifold `M` of dimension `m`: a principal bundle over `M` has exactly one
obstruction class; it is the image of the fundamental class under every classifying map, and the
class of the image of every fundamental cycle; it vanishes exactly when the image of a
fundamental cycle under a classifying map is the boundary of a singular `(m + 1)`-chain of `BG`,
whichever cycle and classifying map are taken; isomorphic bundles have the same class; a
classifying map between two universal bundles carries the class to the class, and whether it
vanishes does not depend on the universal bundle; reversing the orientation changes its sign.

Values: the class of a trivial bundle over a manifold of positive dimension is zero, so that the
image of a fundamental cycle bounds, as the image of the boundary of the `4`-simplex does for a
product bundle over the sphere `S³`; the class of a universal bundle over a manifold is the
fundamental class of the manifold, which does not vanish, so that nothing bounds; for the lattice
bundle `ℝᵈ → ℝᵈ / ℤᵈ` of the torus this gives the class of the loop `t ↦ t` for the circle, a
class pairing to `1` with the cup product of the two winding cocycles for the torus of dimension
two, and a non-zero class for the torus of dimension three; the class of a bundle over the
positive point pairs to `1` with the constant cocycle `1`, so neither its negative nor its double
is the obstruction class; the class of a bundle over the empty manifold is zero.

Nothing is an obstruction class with respect to a bundle that is not universal, nor of a map that
is not a principal bundle.  In the setting of the source, a Lie group and a closed oriented
manifold of dimension three, a principal bundle has exactly one obstruction class.
-/

namespace ObstructionClassSanity

open CategoryTheory AlgebraicTopology BordismB

section Properties

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {m : ℕ} {M : ClosedOrientedManifold m} {P : Type*} [TopologicalSpace P] [MulAction G P]
  {p : P → M.carrier}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of BG)}

/-- Obstruction classes are taken with respect to a universal principal bundle. -/
theorem isUniversalPrincipalBundle_of_isObstructionClass
    (h : IsPrincipalBundle.IsObstructionClass G π M p c) : IsUniversalPrincipalBundle G π := by
  obtain ⟨γ, hγ, -⟩ := h
  exact hγ.1

/-- Only a principal bundle has an obstruction class. -/
theorem isPrincipalBundle_of_isObstructionClass
    (h : IsPrincipalBundle.IsObstructionClass G π M p c) : IsPrincipalBundle G p := by
  obtain ⟨γ, hγ, -⟩ := h
  exact hγ.2.1

/-- A principal bundle over a closed oriented manifold has an obstruction class. -/
theorem exists_isObstructionClass (h : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p) : ∃ c, IsPrincipalBundle.IsObstructionClass G π M p c :=
  h.exists_isObstructionClass hp

/-- A principal bundle has at most one obstruction class: the class does not depend on the
classifying map. -/
theorem eq_of_isObstructionClass
    {c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)}
    (h : IsPrincipalBundle.IsObstructionClass G π M p c)
    (h' : IsPrincipalBundle.IsObstructionClass G π M p c') : c = c' :=
  h.eq h'

/-- **A principal bundle over a closed oriented manifold has exactly one obstruction class.** -/
theorem existsUnique_isObstructionClass (h : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p) : ∃! c, IsPrincipalBundle.IsObstructionClass G π M p c := by
  obtain ⟨c, hc⟩ := h.exists_isObstructionClass (M := M) hp
  exact ⟨c, hc, fun c' hc' => hc'.eq hc⟩

/-- The obstruction class is the image `γ_*[M]` of the fundamental class under any classifying
map `γ` of the bundle. -/
theorem isObstructionClass_iff_eq_map_fundamentalClass {γ : C(M.carrier, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ) :
    IsPrincipalBundle.IsObstructionClass G π M p c ↔
      c = (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom γ)).hom M.fundamentalClass :=
  ⟨fun h => h.eq_map_fundamentalClass hγ, fun h => h ▸ .of_isClassifyingMap hγ⟩

/-- Two classifying maps of a principal bundle carry the fundamental class to the same class. -/
theorem map_fundamentalClass_eq_of_isClassifyingMap {γ₀ γ₁ : C(M.carrier, BG)}
    (h₀ : IsPrincipalBundle.IsClassifyingMap G π p γ₀)
    (h₁ : IsPrincipalBundle.IsClassifyingMap G π p γ₁) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom γ₀)).hom M.fundamentalClass =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom γ₁)).hom M.fundamentalClass :=
  (IsPrincipalBundle.IsObstructionClass.of_isClassifyingMap h₀).eq_map_fundamentalClass h₁

/-- The obstruction class is the homology class of the cycle `γ_♯ z` of the classifying space,
for every classifying map `γ` and every fundamental cycle `z` of the manifold. -/
theorem eq_cycleClass_singularChainPush (h : IsPrincipalBundle.IsObstructionClass G π M p c)
    {γ : C(M.carrier, BG)} (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ)
    {z : singularChain M.carrier m} (hz : Manifold.IsFundamentalCycle M.orientation z) :
    c = cycleClass ℤ (singularChainComplexB ℤ BG) m
      ((singularChainLinearEquivFinsupp ℤ BG m).symm (singularChainPush m γ z)) :=
  h.eq_cycleClass hγ hz

/-- **The obstruction class vanishes exactly when the cycle `γ_♯ z` of the classifying space is
the boundary of a singular chain**, for a classifying map `γ` and a fundamental cycle `z`. -/
theorem eq_zero_iff_exists_boundary (h : IsPrincipalBundle.IsObstructionClass G π M p c)
    {γ : C(M.carrier, BG)} (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ)
    {z : singularChain M.carrier m} (hz : Manifold.IsFundamentalCycle M.orientation z) :
    c = 0 ↔ ∃ b : singularChain BG (m + 1),
      singularChainBoundary BG (m + 1) b = singularChainPush m γ z :=
  h.eq_zero_iff hγ hz

/-- Whether the image of a fundamental cycle under a classifying map bounds depends neither on
the fundamental cycle nor on the classifying map. -/
theorem exists_boundary_iff {γ₀ γ₁ : C(M.carrier, BG)}
    (h₀ : IsPrincipalBundle.IsClassifyingMap G π p γ₀)
    (h₁ : IsPrincipalBundle.IsClassifyingMap G π p γ₁) {z₀ z₁ : singularChain M.carrier m}
    (hz₀ : Manifold.IsFundamentalCycle M.orientation z₀)
    (hz₁ : Manifold.IsFundamentalCycle M.orientation z₁) :
    (∃ b : singularChain BG (m + 1),
        singularChainBoundary BG (m + 1) b = singularChainPush m γ₀ z₀) ↔
      ∃ b : singularChain BG (m + 1),
        singularChainBoundary BG (m + 1) b = singularChainPush m γ₁ z₁ :=
  have h := IsPrincipalBundle.IsObstructionClass.of_isClassifyingMap (M := M) h₀
  (h.eq_zero_iff h₀ hz₀).symm.trans (h.eq_zero_iff h₁ hz₁)

/-- Isomorphic principal bundles have the same obstruction class. -/
theorem isObstructionClass_of_homeomorph (h : IsPrincipalBundle.IsObstructionClass G π M p c)
    {P' : Type*} [TopologicalSpace P'] [MulAction G P'] {p' : P' → M.carrier}
    (hp' : IsPrincipalBundle G p') (Φ : P' ≃ₜ P) (hΦ : ∀ (g : G) (e : P'), Φ (g • e) = g • Φ e)
    (hpΦ : ∀ e : P', p (Φ e) = p' e) : IsPrincipalBundle.IsObstructionClass G π M p' c :=
  h.of_homeomorph hp' Φ hΦ hpΦ

/-- A classifying map `β : BG → BG'` between two universal bundles of the group carries the
obstruction class with respect to the first to the obstruction class with respect to the
second. -/
theorem isObstructionClass_map (h : IsPrincipalBundle.IsObstructionClass G π M p c)
    {EG' : Type*} {BG' : Type} [TopologicalSpace EG'] [TopologicalSpace BG'] [MulAction G EG']
    {π' : EG' → BG'} {β : C(BG, BG')} (hβ : IsPrincipalBundle.IsClassifyingMap G π' π β) :
    IsPrincipalBundle.IsObstructionClass G π' M p
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom β)).hom c) :=
  h.map hβ

/-- Whether the obstruction class vanishes does not depend on the universal bundle: the classes
`c` and `c'` of a bundle with respect to two universal bundles of the group vanish together. -/
theorem eq_zero_iff_eq_zero (h : IsPrincipalBundle.IsObstructionClass G π M p c)
    {EG' : Type*} {BG' : Type} [TopologicalSpace EG'] [TopologicalSpace BG'] [MulAction G EG']
    {π' : EG' → BG'}
    {c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG')}
    (h' : IsPrincipalBundle.IsObstructionClass G π' M p c') : c = 0 ↔ c' = 0 := by
  have hπ := isUniversalPrincipalBundle_of_isObstructionClass h
  have hπ' := isUniversalPrincipalBundle_of_isObstructionClass h'
  obtain ⟨β, hβ⟩ := hπ'.exists_isClassifyingMap_of_isUniversalPrincipalBundle hπ
  rw [h'.eq (h.map hβ)]
  exact (IsPrincipalBundle.IsObstructionClass.map_eq_zero_iff hπ hβ).symm

/-- Reversing the orientation of the manifold changes the sign of the obstruction class. -/
theorem isObstructionClass_reverse_iff :
    IsPrincipalBundle.IsObstructionClass G π M.reverse p c ↔
      IsPrincipalBundle.IsObstructionClass G π M p (-c) :=
  IsPrincipalBundle.IsObstructionClass.reverse_iff

end Properties

section Trivial

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {m : ℕ} {M : ClosedOrientedManifold m} {P : Type*} [TopologicalSpace P] [MulAction G P]
  {p : P → M.carrier}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of BG)}

/-- The obstruction class of a trivial bundle over a manifold of positive dimension vanishes: a
trivial bundle is one whose total space has a continuous map to the group that carries the
action of `g` to left multiplication by `g`. -/
theorem eq_zero_of_continuousMap_smul (h : IsPrincipalBundle.IsObstructionClass G π M p c)
    (τ : C(P, G)) (hτ : ∀ (g : G) (e : P), τ (g • e) = g * τ e) (hm : m ≠ 0) : c = 0 :=
  h.eq_zero_of_smul τ hτ hm

/-- The obstruction class of a product bundle `M × G → M` over a manifold of positive dimension
is zero. -/
theorem isObstructionClass_zero_of_homeomorph_prod (h : IsUniversalPrincipalBundle G π)
    (f : P ≃ₜ M.carrier × G) (hf : ∀ (g : G) (e : P), f (g • e) = ((f e).1, g * (f e).2))
    (hm : m ≠ 0) : IsPrincipalBundle.IsObstructionClass G π M (fun e => (f e).1) 0 := by
  obtain ⟨c, hc⟩ := h.exists_isObstructionClass (M := M) (IsPrincipalBundle.of_homeomorph f hf)
  have h0 : c = 0 := hc.eq_zero_of_smul ⟨fun e => (f e).2, continuous_snd.comp f.continuous⟩
    (fun g e => congrArg Prod.snd (hf g e)) hm
  exact h0 ▸ hc

/-- For a trivial bundle over a manifold of positive dimension, the image of every fundamental
cycle under every classifying map is the boundary of a singular chain of the classifying
space. -/
theorem exists_boundary_of_continuousMap_smul {γ : C(M.carrier, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ) (τ : C(P, G))
    (hτ : ∀ (g : G) (e : P), τ (g • e) = g * τ e) (hm : m ≠ 0) {z : singularChain M.carrier m}
    (hz : Manifold.IsFundamentalCycle M.orientation z) :
    ∃ b : singularChain BG (m + 1),
      singularChainBoundary BG (m + 1) b = singularChainPush m γ z :=
  have h := IsPrincipalBundle.IsObstructionClass.of_isClassifyingMap (M := M) hγ
  (h.eq_zero_iff hγ hz).1 (h.eq_zero_of_smul τ hτ hm)

/-- **The sphere `S³`, the boundary of the `4`-simplex.**  For a product bundle `S³ × G → S³`,
the image under a classifying map of the fundamental cycle of the sphere given by the boundary
of the `4`-simplex is the boundary of a singular `4`-chain of the classifying space. -/
theorem exists_boundary_unitSphere_three {P : Type*} [TopologicalSpace P] [MulAction G P]
    (f : P ≃ₜ (unitSphere 3).carrier × G)
    (hf : ∀ (g : G) (e : P), f (g • e) = ((f e).1, g * (f e).2)) {γ : C((unitSphere 3).carrier, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π (fun e => (f e).1) γ) :
    ∃ b : singularChain BG 4,
      singularChainBoundary BG 4 b =
        singularChainPush 3 γ (Manifold.sphereTriangulationOrientation 3).singularChain :=
  exists_boundary_of_continuousMap_smul (M := unitSphere 3) hγ
    ⟨fun e => (f e).2, continuous_snd.comp f.continuous⟩ (fun g e => congrArg Prod.snd (hf g e))
    (by decide) (Manifold.isFundamentalCycle_sphereTriangulation 3)

/-- The obstruction class of a bundle over the empty manifold is zero. -/
theorem eq_zero_of_empty {P : Type*} [TopologicalSpace P] [MulAction G P]
    {p : P → (ClosedOrientedManifold.empty m).carrier}
    (h : IsPrincipalBundle.IsObstructionClass G π (ClosedOrientedManifold.empty m) p c) :
    c = 0 := by
  obtain ⟨γ, -, rfl⟩ := h
  rw [fundamentalClass_empty, map_zero]

end Trivial

section Universal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}

/-- The obstruction class of a universal bundle over a closed oriented manifold, with respect to
itself, is the fundamental class of the manifold. -/
theorem isObstructionClass_self_iff {m : ℕ} {M : ClosedOrientedManifold m} {π : EG → M.carrier}
    (h : IsUniversalPrincipalBundle G π)
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M.carrier)} :
    IsPrincipalBundle.IsObstructionClass G π M π c ↔ c = M.fundamentalClass :=
  h.isObstructionClass_iff

/-- The obstruction class of a bundle over a non-empty manifold of positive dimension that is
itself universal does not vanish. -/
theorem ne_zero_of_isUniversalPrincipalBundle {d : ℕ} {M : ClosedOrientedManifold (d + 1)}
    [Nonempty M.carrier] {P : Type*} [TopologicalSpace P] [MulAction G P] {p : P → M.carrier}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of BG)}
    (h : IsPrincipalBundle.IsObstructionClass G π M p c) (hp : IsUniversalPrincipalBundle G p) :
    c ≠ 0 :=
  h.ne_zero_of_isUniversalPrincipalBundle hp

/-- For a bundle over a non-empty manifold of positive dimension that is itself universal, the
image of a fundamental cycle under a classifying map is not the boundary of a singular chain of
the classifying space. -/
theorem not_exists_boundary_of_isUniversalPrincipalBundle {d : ℕ}
    {M : ClosedOrientedManifold (d + 1)} [Nonempty M.carrier] {P : Type*} [TopologicalSpace P]
    [MulAction G P] {p : P → M.carrier} (hp : IsUniversalPrincipalBundle G p)
    {γ : C(M.carrier, BG)} (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ)
    {z : singularChain M.carrier (d + 1)} (hz : Manifold.IsFundamentalCycle M.orientation z) :
    ¬ ∃ b : singularChain BG (d + 1 + 1),
      singularChainBoundary BG (d + 1 + 1) b = singularChainPush (d + 1) γ z :=
  have h := IsPrincipalBundle.IsObstructionClass.of_isClassifyingMap (M := M) hγ
  fun hb => h.ne_zero_of_isUniversalPrincipalBundle hp ((h.eq_zero_iff hγ hz).2 hb)

end Universal

section Point

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {P : Type*} [TopologicalSpace P] [MulAction G P] {p : P → point.carrier}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of BG)}

/-- **Dimension zero.**  The obstruction class of a principal bundle over the positive point
pairs to `1` with the constant cocycle `1` of the classifying space: it is the class of a point
of the classifying space. -/
theorem kronecker_one_of_isObstructionClass_point
    (h : IsPrincipalBundle.IsObstructionClass G π point p c) :
    singularCohomologyB.kronecker ℤ BG ℤ 0
      (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero BG⟩) c = 1 :=
  h.kronecker_one_of_point _

/-- The obstruction class of a principal bundle over the positive point is not zero. -/
theorem ne_zero_of_isObstructionClass_point
    (h : IsPrincipalBundle.IsObstructionClass G π point p c) : c ≠ 0 := fun h0 => by
  have h1 := kronecker_one_of_isObstructionClass_point h
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The negative of the obstruction class of a principal bundle over the positive point is not
its obstruction class: the class sees the orientation. -/
theorem not_isObstructionClass_neg_of_point
    (h : IsPrincipalBundle.IsObstructionClass G π point p c) :
    ¬ IsPrincipalBundle.IsObstructionClass G π point p (-c) := fun h' => by
  have h1 := kronecker_one_of_isObstructionClass_point h
  have h2 := kronecker_one_of_isObstructionClass_point h'
  rw [map_neg, h1] at h2
  norm_num at h2

/-- The double of the obstruction class of a principal bundle over the positive point is not its
obstruction class. -/
theorem not_isObstructionClass_two_smul_of_point
    (h : IsPrincipalBundle.IsObstructionClass G π point p c) :
    ¬ IsPrincipalBundle.IsObstructionClass G π point p ((2 : ℤ) • c) := fun h' => by
  have h1 := kronecker_one_of_isObstructionClass_point h
  have h2 := kronecker_one_of_isObstructionClass_point h'
  rw [map_zsmul, h1] at h2
  norm_num at h2

/-- Over the negative point, the obstruction class pairs to `-1` with the constant
cocycle `1`. -/
theorem kronecker_one_of_isObstructionClass_point_reverse
    (h : IsPrincipalBundle.IsObstructionClass G π point.reverse p c) :
    singularCohomologyB.kronecker ℤ BG ℤ 0
      (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocyclesB_zero BG⟩) c = -1 := by
  have h1 := kronecker_one_of_isObstructionClass_point
    (IsPrincipalBundle.IsObstructionClass.reverse_iff.1 h)
  rw [map_neg] at h1
  exact neg_eq_iff_eq_neg.1 h1

/-- **The integers over a point.**  The group of the translations of the line by integers,
mapped to the positive point, has exactly one obstruction class with respect to the universal
bundle `ℝ → ℝ / ℤ`. -/
theorem existsUnique_isObstructionClass_zmultiples_point :
    ∃! c, IsPrincipalBundle.IsObstructionClass (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) point
      (fun _ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) => (0 : EuclideanSpace ℝ (Fin 0)))
      c :=
  existsUnique_isObstructionClass UnitAddCircle.isUniversalPrincipalBundle_coe
    (IsPrincipalBundle.const_of_subsingleton _ (EuclideanSpace ℝ (Fin 0)) 0)

/-- **The integers over a point.**  With respect to the universal bundle `ℝ → ℝ / ℤ`, the
obstruction class of the group of the translations of the line by integers, mapped to the
positive point, pairs to `1` with the constant cocycle `1` of the circle. -/
theorem kronecker_one_of_isObstructionClass_zmultiples_point
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of UnitAddCircle)}
    (h : IsPrincipalBundle.IsObstructionClass (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) point
      (fun _ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) => (0 : EuclideanSpace ℝ (Fin 0)))
      c)
    (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ UnitAddCircle ℤ 0) :
    singularCohomologyB.kronecker ℤ UnitAddCircle ℤ 0
      (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩) c = 1 :=
  h.kronecker_one_of_point h1

end Point

section Torus

/-- **The lattice bundle of the torus.**  The obstruction class of the bundle `ℝᵈ → ℝᵈ / ℤᵈ`,
a universal principal bundle of the lattice, with respect to itself is the fundamental class of
the torus with its standard orientation. -/
theorem isObstructionClass_flatTorus_iff (d : ℕ)
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (Manifold.FlatTorus d))} :
    IsPrincipalBundle.IsObstructionClass (Multiplicative (Manifold.FlatTorus.projHom d).ker)
        (Manifold.FlatTorus.proj (d := d))
        (⟨Manifold.FlatTorus d, Manifold.FlatTorus.orientation d⟩ : ClosedOrientedManifold d)
        (Manifold.FlatTorus.proj (d := d)) c ↔
      c = (⟨Manifold.FlatTorus d, Manifold.FlatTorus.orientation d⟩ :
        ClosedOrientedManifold d).fundamentalClass :=
  (Manifold.FlatTorus.isUniversalPrincipalBundle_proj d).isObstructionClass_iff
    (M := ⟨Manifold.FlatTorus d, Manifold.FlatTorus.orientation d⟩)

/-- **The lattice bundle of the torus.**  In positive dimension, zero is not the obstruction
class of the bundle `ℝᵈ → ℝᵈ / ℤᵈ`. -/
theorem not_isObstructionClass_flatTorus_zero (d : ℕ) :
    ¬ IsPrincipalBundle.IsObstructionClass
      (Multiplicative (Manifold.FlatTorus.projHom (d + 1)).ker)
      (Manifold.FlatTorus.proj (d := d + 1))
      (⟨Manifold.FlatTorus (d + 1), Manifold.FlatTorus.orientation (d + 1)⟩ :
        ClosedOrientedManifold (d + 1))
      (Manifold.FlatTorus.proj (d := d + 1)) 0 := fun h =>
  have : Nonempty (⟨Manifold.FlatTorus (d + 1), Manifold.FlatTorus.orientation (d + 1)⟩ :
    ClosedOrientedManifold (d + 1)).carrier := ⟨(0 : Manifold.FlatTorus (d + 1))⟩
  h.ne_zero_of_isUniversalPrincipalBundle
    (Manifold.FlatTorus.isUniversalPrincipalBundle_proj (d + 1)) rfl

/-- **The torus of dimension three.**  For the bundle `ℝ³ → ℝ³ / ℤ³`, which the identity of the
torus classifies, no fundamental cycle of the torus is the boundary of a singular `4`-chain. -/
theorem not_exists_boundary_flatTorus_three {z : singularChain (Manifold.FlatTorus 3) 3}
    (hz : Manifold.IsFundamentalCycle (Manifold.FlatTorus.orientation 3) z) :
    ¬ ∃ b : singularChain (Manifold.FlatTorus 3) 4,
      singularChainBoundary (Manifold.FlatTorus 3) 4 b =
        singularChainPush 3 (ContinuousMap.id (Manifold.FlatTorus 3)) z :=
  have : Nonempty (⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩ :
    ClosedOrientedManifold 3).carrier := ⟨(0 : Manifold.FlatTorus 3)⟩
  not_exists_boundary_of_isUniversalPrincipalBundle
    (M := ⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩)
    (Manifold.FlatTorus.isUniversalPrincipalBundle_proj 3)
    (Manifold.FlatTorus.isUniversalPrincipalBundle_proj 3).isClassifyingMap_id hz

/-- **The circle.**  The obstruction class of the bundle `ℝ → ℝ / ℤ` is the class of the loop
that runs once around the circle: the path `t ↦ t` from `0` to `1` of the line, read in the
quotient. -/
theorem eq_cycleClass_of_isObstructionClass_circle
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (Manifold.FlatTorus 1))}
    (h : IsPrincipalBundle.IsObstructionClass (Multiplicative (Manifold.FlatTorus.projHom 1).ker)
      (Manifold.FlatTorus.proj (d := 1))
      (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
      (Manifold.FlatTorus.proj (d := 1)) c) :
    c = cycleClass ℤ (singularChainComplexB ℤ (Manifold.FlatTorus 1)) 1
      ((singularChainLinearEquivFinsupp ℤ (Manifold.FlatTorus 1) 1).symm
        (affineChain (Manifold.FlatTorus.projMap 1) ![0, EuclideanSpace.single 0 1])) :=
  ((isObstructionClass_flatTorus_iff 1).1 h).trans fundamentalClass_circle

/-- **The torus of dimension two.**  The obstruction class of the bundle `ℝ² → ℝ² / ℤ²` pairs to
`1` with the cup product of the two winding cocycles of the torus. -/
theorem kronecker_cup_winding_of_isObstructionClass_flatTorus
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (Manifold.FlatTorus 2))}
    (h : IsPrincipalBundle.IsObstructionClass (Multiplicative (Manifold.FlatTorus.projHom 2).ker)
      (Manifold.FlatTorus.proj (d := 2)) flatTorus (Manifold.FlatTorus.proj (d := 2)) c) :
    singularCohomologyB.kronecker ℤ (Manifold.FlatTorus 2) ℤ 2
      (Submodule.Quotient.mk ⟨cochainCup (LinearMap.mul ℤ ℤ) 1 1
        (Manifold.FlatTorus.windingCocycleOne ℤ).1 (Manifold.FlatTorus.windingCocycleTwo ℤ).1,
        cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
          (Manifold.FlatTorus.windingCocycleOne ℤ).2 (Manifold.FlatTorus.windingCocycleTwo ℤ).2⟩)
      c = 1 := by
  rw [(isObstructionClass_flatTorus_iff 2).1 h]
  exact kronecker_cup_winding_fundamentalClass_flatTorus

/-- **The torus of dimension three.**  With respect to the universal bundle `ℝ³ → ℝ³ / ℤ³` of
the lattice, the obstruction class of a product bundle over the torus is zero, while that of the
bundle `ℝ³ → ℝ³ / ℤ³` itself is not: the class tells the two bundles apart. -/
theorem isObstructionClass_zero_flatTorus_three_of_homeomorph_prod {P : Type*}
    [TopologicalSpace P] [MulAction (Multiplicative (Manifold.FlatTorus.projHom 3).ker) P]
    (f : P ≃ₜ Manifold.FlatTorus 3 × Multiplicative (Manifold.FlatTorus.projHom 3).ker)
    (hf : ∀ (g : Multiplicative (Manifold.FlatTorus.projHom 3).ker) (e : P),
      f (g • e) = ((f e).1, g * (f e).2)) :
    IsPrincipalBundle.IsObstructionClass (Multiplicative (Manifold.FlatTorus.projHom 3).ker)
      (Manifold.FlatTorus.proj (d := 3))
      (⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩ : ClosedOrientedManifold 3)
      (fun e => (f e).1) 0 :=
  isObstructionClass_zero_of_homeomorph_prod
    (M := ⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩)
    (Manifold.FlatTorus.isUniversalPrincipalBundle_proj 3) f hf (by decide)

end Torus

section NonExamples

/-- The group of two elements over a point is not a universal bundle, so no class is an
obstruction class with respect to it, not even for this bundle itself over the positive point. -/
theorem not_isObstructionClass_units_int_punit
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of PUnit.{1})) :
    ¬ IsPrincipalBundle.IsObstructionClass ℤˣ (fun _ : ℤˣ => PUnit.unit.{1}) point
      (fun _ : ℤˣ => (0 : EuclideanSpace ℝ (Fin 0))) c := fun h =>
  IsUniversalPrincipalBundle.not_units_int_over_point
    (isUniversalPrincipalBundle_of_isObstructionClass h)

/-- The integers, on which the group of two elements acts by multiplication, mapped to the
positive point, are not a principal bundle, the action fixing `0`; so they have no obstruction
class with respect to Milnor's universal bundle of the group of two elements. -/
theorem not_isObstructionClass_int_point
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (MilnorJoin.Base ℤˣ))) :
    ¬ IsPrincipalBundle.IsObstructionClass ℤˣ (MilnorJoin.proj ℤˣ) point
      (fun _ : ℤ => (0 : EuclideanSpace ℝ (Fin 0))) c := fun h => by
  have h1 : (-1 : ℤˣ) = 1 :=
    (isPrincipalBundle_of_isObstructionClass h).eq_one_of_smul_eq (p := (0 : ℤ)) (by simp)
  exact absurd h1 (by decide)

end NonExamples

section LieGroup

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] {EG : Type*} {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG]
  [MulAction G EG] {π : EG → BG} {M : ClosedOrientedManifold 3} {P : Type*} [TopologicalSpace P]
  [MulAction G P] {p : P → M.carrier}

/-- **The setting of the source.**  For a Lie group `G` with universal bundle `π : EG → BG`, a
principal `G`-bundle over a closed oriented manifold of dimension three has exactly one
obstruction class, in the third homology of `BG`. -/
theorem existsUnique_isObstructionClass_of_lieGroup :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    IsUniversalPrincipalBundle G π → IsPrincipalBundle G p →
      ∃! c, IsPrincipalBundle.IsObstructionClass G π M p c := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact fun h hp => existsUnique_isObstructionClass h hp

/-- **The setting of the source.**  For a Lie group and a manifold of dimension three, the
obstruction class vanishes exactly when the singular `3`-cycle `γ_♯ z` of the classifying space
is the boundary of a singular `4`-chain. -/
theorem eq_zero_iff_exists_boundary_of_lieGroup
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)} {γ : C(M.carrier, BG)} {z : singularChain M.carrier 3}
    (hz : Manifold.IsFundamentalCycle M.orientation z) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    IsPrincipalBundle.IsObstructionClass G π M p c → IsPrincipalBundle.IsClassifyingMap G π p γ →
      (c = 0 ↔
        ∃ b : singularChain BG 4, singularChainBoundary BG 4 b = singularChainPush 3 γ z) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact fun h hγ => h.eq_zero_iff hγ hz

end LieGroup

end ObstructionClassSanity

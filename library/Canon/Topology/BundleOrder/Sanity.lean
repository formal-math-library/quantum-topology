import Canon.Bordism.FundamentalClass.Sanity
import Canon.Lemmas.Topology.BundleOrder
import Canon.Topology.BundleOrder
import Canon.Topology.UniversalPrincipalBundle.Sanity

/-!
# Tests of bundles of order `n`

General properties, for a universal principal bundle `π : EG → BG` of a topological group and a
closed oriented manifold `M` of dimension `m`: an order is positive, and is taken of a principal
bundle with respect to a universal bundle; a bundle is of order `n` exactly when `n` times the
image of the fundamental class under a classifying map vanishes, whichever classifying map is
taken, and exactly when `n` copies of the image of a fundamental cycle bound a singular chain of
`BG`, whichever cycle is taken; the orders of a bundle are the positive multiples of the additive
order of its obstruction class, so they are closed under positive multiples and greatest common
divisors, and a bundle has an order exactly when its obstruction class is a torsion class; the
bundles of order one are those whose obstruction class vanishes; the orders do not depend on the
universal bundle, are the same for isomorphic bundles, and do not change when the orientation is
reversed.

Values: a trivial bundle over a manifold of positive dimension, such as a product bundle over
the sphere `S³`, is of every positive order; the double covering `x ↦ 2 x` of the circle is of
order `n` exactly when `n` is a positive even number; for a finite discrete group, every bundle
over a manifold of dimension one is of the order of the group; the lattice bundle `ℝᵈ → ℝᵈ / ℤᵈ`
of the torus of positive dimension, and every bundle over the positive point, are of no order;
a bundle over the empty manifold is of every positive order.

Nothing has an order with respect to a bundle that is not universal, and a map that is not a
principal bundle has none.  In the setting of the source, a Lie group and a closed oriented
manifold of dimension three, the notion is the one of the source.
-/

namespace BundleOrderSanity

open CategoryTheory AlgebraicTopology BordismB

section Properties

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {m : ℕ} {M : ClosedOrientedManifold m} {P : Type*} [TopologicalSpace P] [MulAction G P]
  {p : P → M.carrier} {n : ℕ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of BG)}

/-- An order of a bundle is a positive number. -/
theorem pos_of_isOfOrder (h : IsPrincipalBundle.IsOfOrder G π M p n) : 0 < n :=
  h.pos

/-- No bundle is of order zero. -/
theorem not_isOfOrder_zero : ¬ IsPrincipalBundle.IsOfOrder G π M p 0 := fun h =>
  lt_irrefl 0 h.pos

/-- Orders are taken with respect to a universal principal bundle. -/
theorem isUniversalPrincipalBundle_of_isOfOrder (h : IsPrincipalBundle.IsOfOrder G π M p n) :
    IsUniversalPrincipalBundle G π :=
  h.isUniversalPrincipalBundle

/-- Only a principal bundle has an order. -/
theorem isPrincipalBundle_of_isOfOrder (h : IsPrincipalBundle.IsOfOrder G π M p n) :
    IsPrincipalBundle G p :=
  h.isPrincipalBundle

/-- **The condition of the source.**  A bundle with classifying map `γ` is of order `n` exactly
when `n` is positive and `n · γ_*[M] = 0`, whichever classifying map is taken. -/
theorem isOfOrder_iff_nsmul_map_fundamentalClass {γ : C(M.carrier, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ) :
    IsPrincipalBundle.IsOfOrder G π M p n ↔
      0 < n ∧ n • (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom γ)).hom M.fundamentalClass = 0 :=
  (IsPrincipalBundle.IsObstructionClass.of_isClassifyingMap hγ).isOfOrder_iff

/-- A bundle is of order `n` exactly when `n` is positive and `n · γ_*[M] = 0` for some
classifying map `γ` of the bundle. -/
theorem isOfOrder_iff_exists_isClassifyingMap :
    IsPrincipalBundle.IsOfOrder G π M p n ↔
      0 < n ∧ ∃ γ : C(M.carrier, BG), IsPrincipalBundle.IsClassifyingMap G π p γ ∧
        n • (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom γ)).hom M.fundamentalClass = 0 :=
  ⟨fun h => ⟨h.pos, by
      obtain ⟨-, -, -, c, ⟨γ, hγ, rfl⟩, h0⟩ := h
      exact ⟨γ, hγ, h0⟩⟩,
    fun ⟨hn, γ, hγ, h0⟩ => (isOfOrder_iff_nsmul_map_fundamentalClass hγ).2 ⟨hn, h0⟩⟩

/-- A bundle with obstruction class `c` is of order `n` exactly when `n` is positive and
`n • c = 0`. -/
theorem isOfOrder_iff_of_isObstructionClass
    (h : IsPrincipalBundle.IsObstructionClass G π M p c) :
    IsPrincipalBundle.IsOfOrder G π M p n ↔ 0 < n ∧ n • c = 0 :=
  h.isOfOrder_iff

/-- **A bundle is of order `n` exactly when `n` copies of the image of a fundamental cycle under
a classifying map bound a singular chain of the classifying space.** -/
theorem isOfOrder_iff_exists_boundary {γ : C(M.carrier, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ) {z : singularChain M.carrier m}
    (hz : Manifold.IsFundamentalCycle M.orientation z) :
    IsPrincipalBundle.IsOfOrder G π M p n ↔ 0 < n ∧ ∃ b : singularChain BG (m + 1),
      singularChainBoundary BG (m + 1) b = n • singularChainPush m γ z :=
  hγ.isOfOrder_iff_exists_boundary hz

/-- Whether `n` copies of the image of a fundamental cycle under a classifying map bound depends
neither on the fundamental cycle nor on the classifying map. -/
theorem exists_boundary_nsmul_iff {γ₀ γ₁ : C(M.carrier, BG)}
    (h₀ : IsPrincipalBundle.IsClassifyingMap G π p γ₀)
    (h₁ : IsPrincipalBundle.IsClassifyingMap G π p γ₁) {z₀ z₁ : singularChain M.carrier m}
    (hz₀ : Manifold.IsFundamentalCycle M.orientation z₀)
    (hz₁ : Manifold.IsFundamentalCycle M.orientation z₁) :
    (∃ b : singularChain BG (m + 1),
        singularChainBoundary BG (m + 1) b = n • singularChainPush m γ₀ z₀) ↔
      ∃ b : singularChain BG (m + 1),
        singularChainBoundary BG (m + 1) b = n • singularChainPush m γ₁ z₁ :=
  have h := IsPrincipalBundle.IsObstructionClass.of_isClassifyingMap (M := M) h₀
  (h.nsmul_eq_zero_iff h₀ hz₀ n).symm.trans (h.nsmul_eq_zero_iff h₁ hz₁ n)

/-- The orders of a bundle with obstruction class `c` are the positive multiples of the additive
order of `c`. -/
theorem isOfOrder_iff_addOrderOf_dvd (h : IsPrincipalBundle.IsObstructionClass G π M p c) :
    IsPrincipalBundle.IsOfOrder G π M p n ↔ 0 < n ∧ addOrderOf c ∣ n :=
  h.isOfOrder_iff_addOrderOf_dvd

/-- A bundle has an order exactly when its obstruction class is a torsion class. -/
theorem exists_isOfOrder_iff_isOfFinAddOrder
    (h : IsPrincipalBundle.IsObstructionClass G π M p c) :
    (∃ n, IsPrincipalBundle.IsOfOrder G π M p n) ↔ IsOfFinAddOrder c := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  exact exists_congr fun n => h.isOfOrder_iff

/-- The least order of a bundle that has an order is the additive order of its obstruction
class. -/
theorem isOfOrder_addOrderOf (h : IsPrincipalBundle.IsObstructionClass G π M p c)
    (hc : IsOfFinAddOrder c) : IsPrincipalBundle.IsOfOrder G π M p (addOrderOf c) :=
  h.isOfOrder_iff_addOrderOf_dvd.2 ⟨hc.addOrderOf_pos, dvd_rfl⟩

/-- The bundles of order one are those whose obstruction class vanishes. -/
theorem isOfOrder_one_iff_isObstructionClass_zero :
    IsPrincipalBundle.IsOfOrder G π M p 1 ↔ IsPrincipalBundle.IsObstructionClass G π M p 0 :=
  IsPrincipalBundle.isOfOrder_one_iff

/-- A bundle is of order one exactly when the image of a fundamental cycle under a classifying
map is the boundary of a singular chain of the classifying space. -/
theorem isOfOrder_one_iff_exists_boundary {γ : C(M.carrier, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ) {z : singularChain M.carrier m}
    (hz : Manifold.IsFundamentalCycle M.orientation z) :
    IsPrincipalBundle.IsOfOrder G π M p 1 ↔ ∃ b : singularChain BG (m + 1),
      singularChainBoundary BG (m + 1) b = singularChainPush m γ z := by
  have h := IsPrincipalBundle.IsObstructionClass.of_isClassifyingMap (M := M) hγ
  rw [h.isOfOrder_iff, one_nsmul, h.eq_zero_iff hγ hz]
  exact and_iff_right one_pos

/-- A bundle of order `n` is of order `k` for every positive multiple `k` of `n`. -/
theorem isOfOrder_of_dvd (h : IsPrincipalBundle.IsOfOrder G π M p n) {k : ℕ} (hk : 0 < k)
    (hnk : n ∣ k) : IsPrincipalBundle.IsOfOrder G π M p k :=
  h.of_dvd hk hnk

/-- A bundle of the orders `n` and `k` is of the order `gcd n k`. -/
theorem isOfOrder_gcd (h : IsPrincipalBundle.IsOfOrder G π M p n) {k : ℕ}
    (hk : IsPrincipalBundle.IsOfOrder G π M p k) :
    IsPrincipalBundle.IsOfOrder G π M p (Nat.gcd n k) :=
  h.gcd hk

/-- The orders of a bundle do not depend on the universal bundle of the group. -/
theorem isOfOrder_iff_of_isUniversalPrincipalBundle (hπ : IsUniversalPrincipalBundle G π)
    {EG' : Type*} {BG' : Type} [TopologicalSpace EG'] [TopologicalSpace BG'] [MulAction G EG']
    {π' : EG' → BG'} (hπ' : IsUniversalPrincipalBundle G π') :
    IsPrincipalBundle.IsOfOrder G π M p n ↔ IsPrincipalBundle.IsOfOrder G π' M p n :=
  ⟨fun h => h.of_isUniversalPrincipalBundle hπ', fun h => h.of_isUniversalPrincipalBundle hπ⟩

/-- Isomorphic principal bundles have the same orders. -/
theorem isOfOrder_of_homeomorph (h : IsPrincipalBundle.IsOfOrder G π M p n) {P' : Type*}
    [TopologicalSpace P'] [MulAction G P'] {p' : P' → M.carrier} (hp' : IsPrincipalBundle G p')
    (Φ : P' ≃ₜ P) (hΦ : ∀ (g : G) (e : P'), Φ (g • e) = g • Φ e)
    (hpΦ : ∀ e : P', p (Φ e) = p' e) : IsPrincipalBundle.IsOfOrder G π M p' n :=
  h.of_homeomorph hp' Φ hΦ hpΦ

/-- Reversing the orientation of the manifold does not change the orders of a bundle. -/
theorem isOfOrder_reverse_iff :
    IsPrincipalBundle.IsOfOrder G π M.reverse p n ↔ IsPrincipalBundle.IsOfOrder G π M p n :=
  IsPrincipalBundle.isOfOrder_reverse_iff

/-- **Torsion homology.**  When the homology group `H_m(BG; ℤ)` is a torsion group, every
principal bundle over a closed oriented manifold of dimension `m` is of some order. -/
theorem exists_isOfOrder_of_isTorsion (hπ : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p)
    (hT : IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of BG))) :
    ∃ n, IsPrincipalBundle.IsOfOrder G π M p n :=
  IsPrincipalBundle.exists_isOfOrder_of_isTorsion hπ hp hT

end Properties

section Trivial

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {m : ℕ} {M : ClosedOrientedManifold m} {P : Type*} [TopologicalSpace P] [MulAction G P]
  {p : P → M.carrier} {n : ℕ}

/-- A trivial bundle over a manifold of positive dimension is of every positive order: a trivial
bundle is one whose total space has a continuous map to the group that carries the action of `g`
to left multiplication by `g`. -/
theorem isOfOrder_of_continuousMap_smul (hπ : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p) (τ : C(P, G)) (hτ : ∀ (g : G) (e : P), τ (g • e) = g * τ e)
    (hm : m ≠ 0) (hn : 0 < n) : IsPrincipalBundle.IsOfOrder G π M p n :=
  (IsPrincipalBundle.isOfOrder_one_of_smul hπ hp τ hτ hm).of_dvd hn (one_dvd n)

/-- A product bundle `M × G → M` over a manifold of positive dimension is of order `n` exactly
when `n` is positive. -/
theorem isOfOrder_homeomorph_prod_iff (hπ : IsUniversalPrincipalBundle G π)
    (f : P ≃ₜ M.carrier × G) (hf : ∀ (g : G) (e : P), f (g • e) = ((f e).1, g * (f e).2))
    (hm : m ≠ 0) : IsPrincipalBundle.IsOfOrder G π M (fun e => (f e).1) n ↔ 0 < n :=
  ⟨fun h => h.pos, fun hn => isOfOrder_of_continuousMap_smul hπ
    (IsPrincipalBundle.of_homeomorph f hf) ⟨fun e => (f e).2, continuous_snd.comp f.continuous⟩
    (fun g e => congrArg Prod.snd (hf g e)) hm hn⟩

/-- **The sphere `S³`.**  A product bundle `S³ × G → S³` is of order one: the image under a
classifying map of the fundamental cycle of the sphere given by the boundary of the `4`-simplex
is the boundary of a singular `4`-chain of the classifying space. -/
theorem isOfOrder_one_unitSphere_three (hπ : IsUniversalPrincipalBundle G π) {P : Type*}
    [TopologicalSpace P] [MulAction G P] (f : P ≃ₜ (unitSphere 3).carrier × G)
    (hf : ∀ (g : G) (e : P), f (g • e) = ((f e).1, g * (f e).2)) :
    IsPrincipalBundle.IsOfOrder G π (unitSphere 3) (fun e => (f e).1) 1 :=
  (isOfOrder_homeomorph_prod_iff (M := unitSphere 3) hπ f hf (by decide)).2 one_pos

/-- A principal bundle over the empty manifold is of every positive order. -/
theorem isOfOrder_empty (hπ : IsUniversalPrincipalBundle G π) {P : Type*} [TopologicalSpace P]
    [MulAction G P] {p : P → (ClosedOrientedManifold.empty m).carrier}
    (hp : IsPrincipalBundle G p) (hn : 0 < n) :
    IsPrincipalBundle.IsOfOrder G π (ClosedOrientedManifold.empty m) p n := by
  obtain ⟨γ, hγ⟩ := hπ.exists_isClassifyingMap hp
  exact ⟨hπ, hp, hn, _, .of_isClassifyingMap hγ, by
    rw [fundamentalClass_empty, map_zero, nsmul_zero]⟩

end Trivial

section DoubleCover

/-- **The double covering of the circle.**  The doubling map `x ↦ 2 x` of the circle `ℝ / ℤ` is
a principal bundle for the group of the translations by its kernel `{0, 1/2}`.  With respect to
any universal bundle of this group it is of order `n` exactly when `n` is a positive even
number: its obstruction class is the non-zero class of order two of the classifying space. -/
theorem isOfOrder_doubleHom_iff {EG : Type*} {BG : Type} [TopologicalSpace EG]
    [TopologicalSpace BG] [MulAction (Multiplicative Manifold.FlatTorus.doubleHom.ker) EG]
    {π : EG → BG}
    (hπ : IsUniversalPrincipalBundle (Multiplicative Manifold.FlatTorus.doubleHom.ker) π)
    (n : ℕ) :
    IsPrincipalBundle.IsOfOrder (Multiplicative Manifold.FlatTorus.doubleHom.ker) π
      (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
      (⇑Manifold.FlatTorus.doubleHom) n ↔ 0 < n ∧ 2 ∣ n :=
  Manifold.FlatTorus.isOfOrder_doubleHom_iff hπ

/-- **The double covering of the circle**, with respect to Milnor's universal bundle of its
group: it is of order `n` exactly when `n` is a positive even number. -/
theorem isOfOrder_doubleHom_milnorJoin_iff (n : ℕ) :
    IsPrincipalBundle.IsOfOrder (Multiplicative Manifold.FlatTorus.doubleHom.ker)
      (MilnorJoin.proj (Multiplicative Manifold.FlatTorus.doubleHom.ker))
      (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
      (⇑Manifold.FlatTorus.doubleHom) n ↔ 0 < n ∧ 2 ∣ n :=
  Manifold.FlatTorus.isOfOrder_doubleHom_iff (IsUniversalPrincipalBundle.milnorJoin_proj _)

/-- The double covering of the circle is of order two. -/
theorem isOfOrder_doubleHom_milnorJoin_two :
    IsPrincipalBundle.IsOfOrder (Multiplicative Manifold.FlatTorus.doubleHom.ker)
      (MilnorJoin.proj (Multiplicative Manifold.FlatTorus.doubleHom.ker))
      (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
      (⇑Manifold.FlatTorus.doubleHom) 2 :=
  (isOfOrder_doubleHom_milnorJoin_iff 2).2 ⟨two_pos, dvd_rfl⟩

/-- The double covering of the circle is not of order one, nor of order three: it is not a
trivial bundle, and its obstruction class is not zero. -/
theorem not_isOfOrder_doubleHom_milnorJoin_one_three :
    ¬ IsPrincipalBundle.IsOfOrder (Multiplicative Manifold.FlatTorus.doubleHom.ker)
        (MilnorJoin.proj (Multiplicative Manifold.FlatTorus.doubleHom.ker))
        (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
        (⇑Manifold.FlatTorus.doubleHom) 1 ∧
      ¬ IsPrincipalBundle.IsOfOrder (Multiplicative Manifold.FlatTorus.doubleHom.ker)
        (MilnorJoin.proj (Multiplicative Manifold.FlatTorus.doubleHom.ker))
        (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
        (⇑Manifold.FlatTorus.doubleHom) 3 :=
  ⟨fun h => absurd ((isOfOrder_doubleHom_milnorJoin_iff 1).1 h).2 (by decide),
    fun h => absurd ((isOfOrder_doubleHom_milnorJoin_iff 3).1 h).2 (by decide)⟩

/-- **Finite groups in dimension one.**  For a finite discrete group, every principal bundle
over a closed oriented manifold of dimension one is of the order of the group: the first
homology of the classifying space is a torsion group, as the odd homology of the classifying
space of a compact Lie group is. -/
theorem isOfOrder_card_of_finite {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [Finite G] {EG : Type*} {BG : Type}
    [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
    (hπ : IsUniversalPrincipalBundle G π) {M : ClosedOrientedManifold 1} {P : Type*}
    [TopologicalSpace P] [MulAction G P] {p : P → M.carrier} (hp : IsPrincipalBundle G p) :
    IsPrincipalBundle.IsOfOrder G π M p (Nat.card G) :=
  IsPrincipalBundle.isOfOrder_card_of_finite hπ hp

/-- **The group of two elements.**  Every principal bundle for the group `{1, -1}` over a closed
oriented manifold of dimension one is of order two. -/
theorem isOfOrder_two_units_int {M : ClosedOrientedManifold 1} {P : Type*} [TopologicalSpace P]
    [MulAction ℤˣ P] {p : P → M.carrier} (hp : IsPrincipalBundle ℤˣ p) :
    IsPrincipalBundle.IsOfOrder ℤˣ (MilnorJoin.proj ℤˣ) M p 2 := by
  have h := isOfOrder_card_of_finite (M := M) (IsUniversalPrincipalBundle.milnorJoin_proj ℤˣ) hp
  rwa [show Nat.card ℤˣ = 2 by simp] at h

end DoubleCover

section NoOrder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}

/-- A bundle over a non-empty manifold of positive dimension that is itself universal is of no
order: its obstruction class generates an infinite cyclic group. -/
theorem not_isOfOrder_of_isUniversalPrincipalBundle {d : ℕ} {M : ClosedOrientedManifold (d + 1)}
    [Nonempty M.carrier] {P : Type*} [TopologicalSpace P] [MulAction G P] {p : P → M.carrier}
    (hp : IsUniversalPrincipalBundle G p) (n : ℕ) : ¬ IsPrincipalBundle.IsOfOrder G π M p n :=
  IsPrincipalBundle.not_isOfOrder_of_isUniversalPrincipalBundle hp n

/-- **The lattice bundle of the torus.**  The bundle `ℝᵈ → ℝᵈ / ℤᵈ` over the torus of positive
dimension, a universal principal bundle of the lattice, is of no order with respect to
itself: the lattice is not compact, and the homology of its classifying space is not torsion. -/
theorem not_isOfOrder_flatTorus (d n : ℕ) :
    ¬ IsPrincipalBundle.IsOfOrder (Multiplicative (Manifold.FlatTorus.projHom (d + 1)).ker)
      (Manifold.FlatTorus.proj (d := d + 1))
      (⟨Manifold.FlatTorus (d + 1), Manifold.FlatTorus.orientation (d + 1)⟩ :
        ClosedOrientedManifold (d + 1))
      (Manifold.FlatTorus.proj (d := d + 1)) n :=
  have : Nonempty (⟨Manifold.FlatTorus (d + 1), Manifold.FlatTorus.orientation (d + 1)⟩ :
    ClosedOrientedManifold (d + 1)).carrier := ⟨(0 : Manifold.FlatTorus (d + 1))⟩
  IsPrincipalBundle.not_isOfOrder_of_isUniversalPrincipalBundle
    (Manifold.FlatTorus.isUniversalPrincipalBundle_proj (d + 1)) n

/-- **The torus of dimension three.**  For the bundle `ℝ³ → ℝ³ / ℤ³`, which the identity of the
torus classifies, no positive number of copies of a fundamental cycle of the torus is the
boundary of a singular `4`-chain. -/
theorem not_exists_boundary_nsmul_flatTorus_three {z : singularChain (Manifold.FlatTorus 3) 3}
    (hz : Manifold.IsFundamentalCycle (Manifold.FlatTorus.orientation 3) z) {n : ℕ}
    (hn : 0 < n) :
    ¬ ∃ b : singularChain (Manifold.FlatTorus 3) 4,
      singularChainBoundary (Manifold.FlatTorus 3) 4 b =
        n • singularChainPush 3 (ContinuousMap.id (Manifold.FlatTorus 3)) z := fun hb =>
  not_isOfOrder_flatTorus 2 n
    ((isOfOrder_iff_exists_boundary
      (M := ⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩)
      (Manifold.FlatTorus.isUniversalPrincipalBundle_proj 3).isClassifyingMap_id hz).2 ⟨hn, hb⟩)

/-- **The torus of dimension three.**  With respect to the universal bundle `ℝ³ → ℝ³ / ℤ³` of
the lattice, a product bundle over the torus is of order one, while the bundle `ℝ³ → ℝ³ / ℤ³`
itself is of no order. -/
theorem isOfOrder_one_flatTorus_three_of_homeomorph_prod {P : Type*} [TopologicalSpace P]
    [MulAction (Multiplicative (Manifold.FlatTorus.projHom 3).ker) P]
    (f : P ≃ₜ Manifold.FlatTorus 3 × Multiplicative (Manifold.FlatTorus.projHom 3).ker)
    (hf : ∀ (g : Multiplicative (Manifold.FlatTorus.projHom 3).ker) (e : P),
      f (g • e) = ((f e).1, g * (f e).2)) :
    IsPrincipalBundle.IsOfOrder (Multiplicative (Manifold.FlatTorus.projHom 3).ker)
      (Manifold.FlatTorus.proj (d := 3))
      (⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩ : ClosedOrientedManifold 3)
      (fun e => (f e).1) 1 :=
  (isOfOrder_homeomorph_prod_iff
    (M := ⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩)
    (Manifold.FlatTorus.isUniversalPrincipalBundle_proj 3) f hf (by decide)).2 one_pos

/-- **Dimension zero.**  A principal bundle over the positive point is of no order: its
obstruction class is the class of a point of the classifying space. -/
theorem not_isOfOrder_point {P : Type*} [TopologicalSpace P] [MulAction G P]
    {p : P → point.carrier} (n : ℕ) : ¬ IsPrincipalBundle.IsOfOrder G π point p n :=
  IsPrincipalBundle.not_isOfOrder_point n

end NoOrder

section NonExamples

/-- The group of two elements over a point is not a universal bundle, so nothing has an order
with respect to it. -/
theorem not_isOfOrder_units_int_punit {m : ℕ} (M : ClosedOrientedManifold m) {P : Type*}
    [TopologicalSpace P] [MulAction ℤˣ P] (p : P → M.carrier) (n : ℕ) :
    ¬ IsPrincipalBundle.IsOfOrder ℤˣ (fun _ : ℤˣ => PUnit.unit.{1}) M p n := fun h =>
  IsUniversalPrincipalBundle.not_units_int_over_point h.isUniversalPrincipalBundle

/-- The integers, on which the group of two elements acts by multiplication, mapped to a point
of the circle, are not a principal bundle, the action fixing `0`; so they are of no order with
respect to Milnor's universal bundle of the group of two elements. -/
theorem not_isOfOrder_int_circle (n : ℕ) :
    ¬ IsPrincipalBundle.IsOfOrder ℤˣ (MilnorJoin.proj ℤˣ)
      (⟨Manifold.FlatTorus 1, Manifold.FlatTorus.orientation 1⟩ : ClosedOrientedManifold 1)
      (fun _ : ℤ => (0 : Manifold.FlatTorus 1)) n := fun h => by
  have h1 : (-1 : ℤˣ) = 1 := h.isPrincipalBundle.eq_one_of_smul_eq (p := (0 : ℤ)) (by simp)
  exact absurd h1 (by decide)

end NonExamples

section LieGroup

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] {EG : Type*} {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG]
  [MulAction G EG] {π : EG → BG} {M : ClosedOrientedManifold 3} {P : Type*} [TopologicalSpace P]
  [MulAction G P] {p : P → M.carrier} {n : ℕ}

/-- **The setting of the source.**  For a Lie group `G` with universal bundle `π : EG → BG`, a
principal `G`-bundle over a closed oriented manifold `M` of dimension three with classifying
map `γ` is of order `n` exactly when `n` is positive and `n · γ_*[M] = 0` in the third homology
of `BG`. -/
theorem isOfOrder_iff_of_lieGroup {γ : C(M.carrier, BG)} :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    IsPrincipalBundle.IsClassifyingMap G π p γ →
      (IsPrincipalBundle.IsOfOrder G π M p n ↔
        0 < n ∧ n • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom γ)).hom M.fundamentalClass = 0) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact fun hγ => isOfOrder_iff_nsmul_map_fundamentalClass hγ

/-- **The setting of the source.**  For a Lie group and a manifold of dimension three, a bundle
is of order `n` exactly when `n` is positive and `n` copies of the singular `3`-cycle `γ_♯ z`
of the classifying space bound a singular `4`-chain. -/
theorem isOfOrder_iff_exists_boundary_of_lieGroup {γ : C(M.carrier, BG)}
    {z : singularChain M.carrier 3} (hz : Manifold.IsFundamentalCycle M.orientation z) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    IsPrincipalBundle.IsClassifyingMap G π p γ →
      (IsPrincipalBundle.IsOfOrder G π M p n ↔ 0 < n ∧ ∃ b : singularChain BG 4,
        singularChainBoundary BG 4 b = n • singularChainPush 3 γ z) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact fun hγ => isOfOrder_iff_exists_boundary hγ hz

/-- **The setting of the source.**  For a Lie group whose classifying space has torsion third
homology, as a compact Lie group has, every principal bundle over a closed oriented manifold of
dimension three is of some order. -/
theorem exists_isOfOrder_of_lieGroup :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    IsUniversalPrincipalBundle G π → IsPrincipalBundle G p →
      IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of BG)) →
      ∃ n, IsPrincipalBundle.IsOfOrder G π M p n := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact fun hπ hp hT => exists_isOfOrder_of_isTorsion hπ hp hT

end LieGroup

end BundleOrderSanity

/-
Tests for prime manifolds and iterated connected sums.
-/
import Canon.TopManifold.PrimeDecomposition
import Canon.TopManifold.ConnectedSum.Sanity
import Canon.Manifold3.Irreducible
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.Manifold.Orientation.CircleProdSphere
import Canon.Lemmas.Schoenflies.Bounded
import Canon.Lemmas.TopManifold.PrimeCircleSphere
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Tests for `TopManifold.IsPrime` and `TopManifold.IsIteratedConnectedSum`

* Prime manifolds: the sphere of dimension three (`isPrime_sphere`) and Euclidean three-space
  (`isPrime_euclideanSpace`), which is a sum in which only one summand is a sphere
  (`exists_isPrime_eq_sum`); primeness only depends on the oriented homeomorphism type
  (`isPrime_of_homeomorphic`).
* Irreducible manifolds are prime (`isPrime_of_isIrreducible`), so the 3-torus, a compact example
  other than the sphere, is (`isPrime_of_homeomorph_torus`).
* The product of a circle and a sphere is prime (`exists_isPrime_circle_prod_sphere`).
* The empty manifold is not prime (`not_isPrime_of_isEmpty`), nor is a manifold in two pieces
  (`not_isPrime_of_isClopen`).
* The summands of a compact sum are compact (`compactSpace_summands_of_isConnectedSum`).
* Manifolds which are not prime: Euclidean space of any positive dimension minus a point, the sum
  of two Euclidean spaces (`exists_not_isPrime`), and sums of connected 3-manifolds that are not
  simply connected (`not_isPrime_of_isConnectedSum`).
* Iterated sums: two summands give the connected sum, in either order
  (`isIteratedConnectedSum_pair`, `isIteratedConnectedSum_pair_comm`); the notion only depends on
  the oriented homeomorphism type of the sum (`isIteratedConnectedSum_of_homeomorphic`).
* Laws from dimension two on, for connected summands: neither the brackets nor the order matter
  (`isIteratedConnectedSum_iff_exists_append`, `isIteratedConnectedSum_iff_of_perm`), and closed
  manifolds have a sum, which is closed (`exists_isIteratedConnectedSum_closed`).
* Agreement: `N # N₁ # ⋯ # N_r` is what arises from `N` by the gluings of the source
  (`isIteratedConnectedSum_iff_isSuccessiveGluing`).
* A closed prime decomposition: `T³ # (S¹ × S²) # T³` (`exists_isIteratedConnectedSum_primes`).
* From dimension three on, the fundamental group is the free product of those of the summands
  (`nonempty_coprodI_mulEquiv_of_isIteratedConnectedSum`).  It is free of rank `r` for `r` copies of
  `S¹ × S²` (`nonempty_freeGroup_mulEquiv_of_circle_prod_sphere`), so their number is determined by
  the sum (`length_eq_of_circle_prod_sphere`).
* Values: any number of spheres add up to a sphere (`isIteratedConnectedSum_replicate_sphere`),
  spheres and one Euclidean space, in any order, to Euclidean space
  (`isIteratedConnectedSum_spheres_euclidean`).
* Two Euclidean spaces, with or without a sphere, add up to punctured Euclidean space
  (`exists_isIteratedConnectedSum_punctured`).
* Non-examples: sums of compact manifolds are compact, so Euclidean space is no such sum
  (`not_isIteratedConnectedSum_euclidean`); a positive point is not the sum of a single negative
  point (`not_isIteratedConnectedSum_singleton_neg`), and two single points have no sum
  (`not_isIteratedConnectedSum_points`).
-/

namespace TopManifold

open Set Topology Metric Function
open scoped Manifold

section Prime

/-- A summand is a three-sphere when the sphere of the sum bounds a ball in the sum. -/
theorem nonempty_homeomorph_sphere_or_of_ball {A B P : OrientedManifold.{0} 3}
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    {i₁ : EuclideanSpace ℝ (Fin 3) → A.carrier} {i₂ : EuclideanSpace ℝ (Fin 3) → B.carrier}
    {j₁ : A.carrier → P.carrier} {j₂ : B.carrier → P.carrier}
    (h1 : IsOpenEmbedding i₁) (h2 : IsOpenEmbedding i₂)
    (h3 : IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁))
    (h4 : IsOpenEmbedding (({i₂ 0}ᶜ : Set B.carrier).domRestrict j₂))
    (h7 : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (h8 : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (h9 : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)))
    {g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → P.carrier} (hg : IsEmbedding g)
    (hgo : IsOpen (g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}))
    (hgS : g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = j₁ '' (i₁ '' sphere 0 1)) :
    Nonempty (A.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      Nonempty (B.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := A.t2Space
  have := B.t2Space
  have := P.t2Space
  have hl₁ : IsLocalHomeomorphOn j₁ {i₁ 0}ᶜ :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2
      fun _ hx => ⟨_, isOpen_compl_singleton.mem_nhds hx, h3⟩
  have hl₂ : IsLocalHomeomorphOn j₂ {i₂ 0}ᶜ :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2
      fun _ hx => ⟨_, isOpen_compl_singleton.mem_nhds hx, h4⟩
  rcases Manifold3.exists_isEmbedding_range_eq_compl_image_ball_of_sum
      (by simp [← Module.finrank_eq_rank]) h1 h2 hl₁
      (injOn_iff_injective.2 h3.injective) hl₂ (injOn_iff_injective.2 h4.injective) h7 h8 h9 hg hgo
      hgS with ⟨φ, hφ, hφr, hφS⟩ | ⟨φ, hφ, hφr, hφS⟩
  · exact Or.inl (Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball h1 hφ hφr hφS)
  · exact Or.inr (Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball h2 hφ hφr hφS)

/-- The bicollar of the sphere of a sum, read in an open set of the sum which is Euclidean space
and contains it, bounds a ball there. -/
theorem exists_ball_of_chart {P : Type} [TopologicalSpace P]
    {s : EuclideanSpace ℝ (Fin 3) → P} (hs : IsOpenEmbedding s)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → P} (hc : IsOpenEmbedding c)
    (hcs : range c ⊆ range s) :
    ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → P, IsEmbedding g ∧
      IsOpen (g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
      g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun u => c (u, 0) := by
  choose d hd using fun q => hcs ⟨q, rfl⟩
  have hdo : IsOpenEmbedding d := IsOpenEmbedding.of_comp d hs (by
    rw [show s ∘ d = c from funext hd]; exact hc)
  obtain ⟨f, hf, hfo, hfS⟩ :=
    Schoenflies.exists_ball_of_bicollar (by simp [← Module.finrank_eq_rank]) hdo
  refine ⟨s ∘ f, hs.isEmbedding.comp hf, by rw [image_comp]; exact hs.isOpenMap _ hfo, ?_⟩
  rw [image_comp, hfS, ← range_comp]
  exact congrArg range (funext fun u => hd _)

/-- **Example.**  The sphere of dimension three is prime: away from a point of the sphere of a
sum the generalized Schoenflies theorem makes one of its two sides a ball. -/
theorem isPrime_sphere {P : OrientedManifold.{0} 3}
    (e : P.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsPrime P := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous, ?_⟩
  rintro A B hA hB ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, h8, h9⟩
  have := A.t2Space
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨r, hr, hre, hrr⟩ :=
    Manifold3.RoundSphere.exists_isOpenEmbedding_radial (EuclideanSpace ℝ (Fin 3))
  have hr0 : ∀ q, i₁ (r q) ∈ ({i₁ 0}ᶜ : Set A.carrier) := fun q h =>
    (hrr ▸ mem_range_self q : r q ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) (h1.injective h)
  have hcol : IsOpenEmbedding fun q => j₁ (i₁ (r q)) :=
    h3.comp (f := fun q => (⟨_, hr0 q⟩ : ({i₁ 0}ᶜ : Set A.carrier)))
      (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal (h1.comp hr))
  let ρ : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univUnitBall
  have hρ : IsOpenEmbedding (ρ : ℝ → ℝ) :=
    ρ.isOpenEmbedding OpenPartialHomeomorph.univUnitBall_source
  have hρ1 : ∀ t, |ρ t| < 1 := fun t => by
    have h := ρ.map_source (x := t)
      (by rw [OpenPartialHomeomorph.univUnitBall_source]; exact mem_univ t)
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, Real.norm_eq_abs] at h
    exact h
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let c := fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => j₁ (i₁ (r (q.1, ρ q.2)))
  have hc : IsOpenEmbedding c := hcol.comp (IsOpenEmbedding.id.prodMap hρ)
  let v := e (j₁ (i₁ (r (v₀, 2))))
  let st := (stereographic' 3 v).symm
  have hst : IsOpenEmbedding (e.symm ∘ st) := e.symm.isOpenEmbedding.comp
    (st.isOpenEmbedding (by simp [st]))
  obtain ⟨g, hg, hgo, hgS⟩ := exists_ball_of_chart hst hc fun x ⟨q, hq⟩ => by
    have hne : e x ≠ v := fun h => by
      have h' : c q = j₁ (i₁ (r (v₀, 2))) := hq.trans (e.injective h)
      have := hρ1 q.2
      rw [show ρ q.2 = 2 from congrArg Prod.snd (hcol.injective h')] at this
      norm_num at this
    refine ⟨stereographic' 3 v (e x), ?_⟩
    simp only [Function.comp_apply, st]
    rw [(stereographic' 3 v).left_inv (by simpa using hne), e.symm_apply_apply]
  refine nonempty_homeomorph_sphere_or_of_ball h1 h2 h3 h4 h7 h8 h9 hg hgo ?_
  rw [hgS]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, u.2, rfl⟩, by simp [c, hre, ρ]⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨⟨u, hu⟩, by simp [c, hre, ρ]⟩

/-- **Example.**  Euclidean three-space is prime: by the generalized Schoenflies theorem one of
the two sides of the sphere of a sum is a ball. -/
theorem isPrime_euclideanSpace {P : OrientedManifold.{0} 3}
    (e : P.carrier ≃ₜ EuclideanSpace ℝ (Fin 3)) : IsPrime P := by
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous, ?_⟩
  rintro A B hA hB ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, h8, h9⟩
  have := A.t2Space
  obtain ⟨r, hr, hre, hrr⟩ :=
    Manifold3.RoundSphere.exists_isOpenEmbedding_radial (EuclideanSpace ℝ (Fin 3))
  have hr0 : ∀ q, i₁ (r q) ∈ ({i₁ 0}ᶜ : Set A.carrier) := fun q h =>
    (hrr ▸ mem_range_self q : r q ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) (h1.injective h)
  have hc : IsOpenEmbedding fun q => j₁ (i₁ (r q)) :=
    h3.comp (f := fun q => (⟨_, hr0 q⟩ : ({i₁ 0}ᶜ : Set A.carrier)))
      (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal (h1.comp hr))
  obtain ⟨g, hg, hgo, hgS⟩ := exists_ball_of_chart e.symm.isOpenEmbedding hc
    fun x _ => ⟨e x, e.symm_apply_apply x⟩
  refine nonempty_homeomorph_sphere_or_of_ball h1 h2 h3 h4 h7 h8 h9 hg hgo ?_
  rw [hgS]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, u.2, rfl⟩, by simp [hre]⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨⟨u, hu⟩, by simp [hre]⟩

/-- A space homeomorphic to Euclidean space of positive dimension is not homeomorphic to a
sphere. -/
theorem not_homeomorph_sphere_of_homeomorph_euclideanSpace {n : ℕ} [NeZero n] {X : Type}
    [TopologicalSpace X] (e : X ≃ₜ EuclideanSpace ℝ (Fin n)) :
    ¬ Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  rintro ⟨s⟩
  have := (s.symm.trans e).compactSpace
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))).noncompact_univ isCompact_univ

/-- Oriented spheres and Euclidean spaces, with the sum `ℝⁿ # Sⁿ = ℝⁿ`. -/
theorem exists_euclidean_sphere_pair (n : ℕ) [NeZero n] :
    ∃ E S : OrientedManifold.{0} n, Nonempty (E.carrier ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsConnectedSum E S E ∧ IsConnectedSum S S S := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 n)
    (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).1 (Manifold.isOrientable_sphere n)
  rw [finrank_euclideanSpace_fin] at h
  obtain ⟨oS⟩ := h
  obtain ⟨oE⟩ := nonempty_orientation_euclideanSpace n
  exact ⟨⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, oE⟩,
    ⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, oS⟩, ⟨Homeomorph.refl _⟩,
    ⟨Homeomorph.refl _⟩, isConnectedSum_euclidean_sphere _ oS oE, isConnectedSum_sphere _ oS⟩

/-- **Example (a trivial sum).**  Euclidean three-space is prime and is, in either order, a sum
in which exactly one of the two summands is a sphere. -/
theorem exists_isPrime_eq_sum :
    ∃ E S : OrientedManifold.{0} 3, ConnectedSpace E.carrier ∧ ConnectedSpace S.carrier ∧
      IsPrime E ∧ IsConnectedSum E S E ∧ IsConnectedSum S E E ∧
      ¬ Nonempty (E.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      Nonempty (S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨E, S, ⟨e⟩, ⟨s⟩, hsum, -⟩ := exists_euclidean_sphere_pair 3
  have : ConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact ⟨E, S, e.symm.surjective.connectedSpace e.symm.continuous,
    s.symm.surjective.connectedSpace s.symm.continuous, isPrime_euclideanSpace e, hsum,
    isConnectedSum_symm hsum, not_homeomorph_sphere_of_homeomorph_euclideanSpace e, ⟨s⟩⟩

/-- **Non-example.**  Euclidean space minus a point, the sum of two Euclidean spaces, is not
prime. -/
theorem exists_not_isPrime (n : ℕ) [NeZero n] :
    ∃ P : OrientedManifold.{0} n,
      Nonempty (P.carrier ≃ₜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) ∧ ¬ IsPrime P := by
  obtain ⟨A, B, P, ⟨a⟩, ⟨b⟩, hP, h⟩ := exists_isConnectedSum_punctured n
  refine ⟨P, hP, fun hp => ?_⟩
  have hA : ConnectedSpace A.carrier := a.symm.surjective.connectedSpace a.symm.continuous
  have hB : ConnectedSpace B.carrier := b.symm.surjective.connectedSpace b.symm.continuous
  rcases hp.2 A B hA hB h with h' | h'
  · exact not_homeomorph_sphere_of_homeomorph_euclideanSpace a h'
  · exact not_homeomorph_sphere_of_homeomorph_euclideanSpace b h'

/-- **Non-example.**  The empty manifold is not prime. -/
theorem not_isPrime_of_isEmpty {n : ℕ} {P : OrientedManifold.{0} n} [IsEmpty P.carrier] :
    ¬ IsPrime P := fun h =>
  have := h.1
  isEmptyElim (Classical.arbitrary P.carrier)

/-- **Non-example.**  A manifold in two pieces, such as two three-spheres side by side, is not
prime. -/
theorem not_isPrime_of_isClopen {n : ℕ} {P : OrientedManifold.{0} n} {U : Set P.carrier}
    (hU : IsClopen U) (h₁ : U.Nonempty) (h₂ : Uᶜ.Nonempty) : ¬ IsPrime P := fun h =>
  have := h.1
  (isClopen_iff.1 hU).elim h₁.ne_empty fun h => h₂.ne_empty (compl_empty_iff.2 h)

/-- **Property.**  Primeness only depends on the oriented homeomorphism type. -/
theorem isPrime_of_homeomorphic {n : ℕ} {P P' : OrientedManifold.{0} n} (hP : IsPrime P)
    (h : P.Homeomorphic P') : IsPrime P' := by
  obtain ⟨f, -⟩ := id h
  have := hP.1
  exact ⟨f.surjective.connectedSpace f.continuous, fun A B hA hB hsum =>
    hP.2 A B hA hB (isConnectedSum_of_homeomorphic hsum (homeomorphic_symm h))⟩

/-- **Property.**  An irreducible connected oriented 3-manifold is prime. -/
theorem isPrime_of_isIrreducible {P : OrientedManifold.{0} 3} [hc : ConnectedSpace P.carrier]
    (hP : Manifold3.IsIrreducible P.carrier) : IsPrime P := by
  refine ⟨hc, fun A B hA hB h => ?_⟩
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, h8, h9⟩ := h
  have := A.t2Space
  have := B.t2Space
  have := P.t2Space
  have hloc : ∀ {X : Type} [TopologicalSpace X] (j : X → P.carrier) (s : Set X),
      IsOpen s → IsOpenEmbedding (s.domRestrict j) → IsLocalHomeomorphOn j s := by
    intro X _ j s hs hj
    refine IsLocalHomeomorphOn.mk j s fun x hx => ?_
    have : Nonempty s := ⟨⟨x, hx⟩⟩
    let e := (hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
      (hj.toOpenPartialHomeomorph _)
    refine ⟨e, ?_, fun y hy => ?_⟩
    · simp [e, hx]
    · have hys : y ∈ s := by simpa [e] using hy
      have h' : (hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm y =
          (⟨y, hys⟩ : s) :=
        hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := (⟨y, hys⟩ : s))
      simp only [e, OpenPartialHomeomorph.coe_trans, Function.comp_apply, h']
      rfl
  exact Manifold3.nonempty_homeomorph_sphere_of_sum hP h1 h2
    (hloc j₁ _ isOpen_compl_singleton h3) (injOn_iff_injective.2 h3.injective)
    (hloc j₂ _ isOpen_compl_singleton h4) (injOn_iff_injective.2 h4.injective) h7 h8 h9

/-- **Example.**  An oriented 3-torus is prime. -/
theorem isPrime_of_homeomorph_torus {P : OrientedManifold.{0} 3}
    (e : P.carrier ≃ₜ (Circle × Circle) × Circle) : IsPrime P :=
  have := e.symm.surjective.connectedSpace e.symm.continuous
  isPrime_of_isIrreducible fun c hc => Manifold3.forall_bicollar_exists_ball_of_homeomorph e.symm
    (fun _ h => Manifold3.exists_ball_of_bicollar_torus3 h) c hc

/-- **Property.**  The summands of a compact connected sum are compact. -/
theorem compactSpace_summands_of_isConnectedSum {n : ℕ} {M N P : OrientedManifold.{0} n}
    [CompactSpace P.carrier] (h : IsConnectedSum M N P) :
    CompactSpace M.carrier ∧ CompactSpace N.carrier := by
  suffices key : ∀ M N : OrientedManifold.{0} n, IsConnectedSum M N P → CompactSpace M.carrier from
    ⟨key M N h, key N M (isConnectedSum_symm h)⟩
  clear h M N
  intro M N h
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, h8, h9⟩ := h
  have := M.t2Space
  have := N.t2Space
  let A : Set M.carrier := (i₁ '' ball 0 1)ᶜ
  have hA0 : A ⊆ ({i₁ 0}ᶜ : Set M.carrier) := fun m hm hm0 =>
    hm ⟨0, mem_ball_self one_pos, hm0.symm⟩
  have hcl : IsClosed (j₁ '' A) := by
    have hB : IsOpen (i₂ '' closedBall 0 1)ᶜ :=
      ((isCompact_closedBall 0 1).image h2.continuous).isClosed.isOpen_compl
    have hB0 : (i₂ '' closedBall 0 1)ᶜ ⊆ ({i₂ 0}ᶜ : Set N.carrier) := fun m hm hm0 =>
      hm ⟨0, mem_closedBall_self zero_le_one, hm0.symm⟩
    have hj : IsOpen (j₂ '' (i₂ '' closedBall 0 1)ᶜ) := by
      have e : j₂ '' (i₂ '' closedBall 0 1)ᶜ = ({i₂ 0}ᶜ : Set N.carrier).domRestrict j₂ ''
          (Subtype.val ⁻¹' (i₂ '' closedBall 0 1)ᶜ) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, hB0 hz⟩, hz, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, rfl⟩
      rw [e]
      exact h4.isOpenMap _ (hB.preimage continuous_subtype_val)
    convert hj.isClosed_compl using 1
    ext p
    constructor
    · rintro ⟨m, hm, rfl⟩ ⟨q, hq, hqm⟩
      have hp : j₁ m ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ :=
        ⟨⟨m, hA0 hm, rfl⟩, q, hB0 hq, hqm⟩
      rw [h8] at hp
      obtain ⟨_, ⟨x, hx, rfl⟩, hxm⟩ := hp
      have hxm' : i₁ x = m := (injOn_iff_injective.2 h3.injective)
        (fun h0 => hx (h1.injective h0)) (hA0 hm) hxm
      have hq' : q = i₂ (EuclideanGeometry.inversion 0 1 x) := (injOn_iff_injective.2 h4.injective)
        (hB0 hq) (fun h0 => inversion_ne_zero' hx (h2.injective h0)) (by rw [hqm, ← hxm, h9 x hx])
      have hx1 : ¬ dist x 0 < 1 := fun h' => hm ⟨x, mem_ball.2 h', hxm'⟩
      refine hq ⟨_, mem_closedBall.2 ?_, hq'.symm⟩
      rw [EuclideanGeometry.dist_inversion_center, one_pow, div_le_one (dist_pos.2 hx)]
      linarith
    · intro hp
      rcases (h7.symm ▸ mem_univ p : p ∈ j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ) with
        ⟨m, hm, rfl⟩ | ⟨q, hq, rfl⟩
      · refine ⟨m, fun hmb => ?_, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hmb
        have hx0 : x ≠ 0 := fun h0 => hm (by rw [h0]; rfl)
        refine hp ⟨i₂ (EuclideanGeometry.inversion 0 1 x), ?_, (h9 x hx0).symm⟩
        rintro ⟨y, hy, hyx⟩
        rw [h2.injective hyx, mem_closedBall, EuclideanGeometry.dist_inversion_center, one_pow,
          div_le_one (dist_pos.2 hx0)] at hy
        exact absurd (mem_ball.1 hx) (not_lt.2 hy)
      · have hqb : q ∈ i₂ '' closedBall 0 1 := by
          by_contra hqb
          exact hp ⟨q, hqb, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hqb
        have hy0 : y ≠ 0 := fun h0 => hq (by rw [h0]; rfl)
        refine ⟨i₁ (EuclideanGeometry.inversion 0 1 y), ?_, ?_⟩
        · rintro ⟨x, hx, hxy⟩
          rw [h1.injective hxy, mem_ball, EuclideanGeometry.dist_inversion_center, one_pow,
            div_lt_one (dist_pos.2 hy0)] at hx
          exact absurd (mem_closedBall.1 hy) (not_le.2 hx)
        · rw [h9 _ (inversion_ne_zero' hy0), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have hAc : IsCompact A := by
    have h' : IsCompact (Subtype.val ⁻¹' A : Set ({i₁ 0}ᶜ : Set M.carrier)) := by
      rw [h3.isEmbedding.isCompact_iff]
      convert hcl.isCompact using 1
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hA0 hz⟩, hz, rfl⟩
    have := h'.image continuous_subtype_val
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hA0] at this
  refine ⟨?_⟩
  have hu : A ∪ i₁ '' closedBall 0 1 = univ := eq_univ_of_forall fun m => by
    by_cases hm : m ∈ i₁ '' ball 0 1
    · exact Or.inr (image_mono ball_subset_closedBall hm)
    · exact Or.inl hm
  rw [← hu]
  exact hAc.union ((isCompact_closedBall 0 1).image h1.continuous)

/-- **Example.**  The product of a circle and a 2-sphere is prime, though not irreducible. -/
theorem exists_isPrime_circle_prod_sphere :
    ∃ P : OrientedManifold.{0} 3,
      Nonempty (P.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsPrime P := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := (Manifold.isOrientableB_iff_nonempty_orientation (I := (𝓡 1).prod (𝓡 2))
    (M := Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).1
    ⟨Surface.circleOrientation.prod (Manifold.sphereOrientation 2)⟩
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 by simp] at h
  obtain ⟨o⟩ := h
  have hS : IsTopologicalManifold 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsTopologicalManifold.of_chartedSpace_euclideanSpace
  exact ⟨⟨_, (hS.prod_one isTopologicalManifold_circle).of_homeomorph (Homeomorph.prodComm _ _), o⟩,
    ⟨Homeomorph.refl _⟩, isPrime_of_homeomorph_circle_prod_sphere (Homeomorph.refl _)⟩

/-- **Non-example.**  A sum of two connected 3-manifolds that are not simply connected is not
prime. -/
theorem not_isPrime_of_isConnectedSum {A B P : OrientedManifold.{0} 3}
    [hA : ConnectedSpace A.carrier] [hB : ConnectedSpace B.carrier]
    (ha : ¬ SimplyConnectedSpace A.carrier) (hb : ¬ SimplyConnectedSpace B.carrier)
    (h : IsConnectedSum A B P) : ¬ IsPrime P := fun hP =>
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  (hP.2 A B hA hB h).elim (fun ⟨e⟩ => ha e.toHomotopyEquiv.simplyConnectedSpace)
    fun ⟨e⟩ => hb e.toHomotopyEquiv.simplyConnectedSpace

end Prime

section Iterated

variable {n : ℕ} {A B C M P P' : OrientedManifold.{0} n}

/-- **Property.**  An iterated sum of two manifolds is their connected sum. -/
theorem isIteratedConnectedSum_pair : IsIteratedConnectedSum [A, B] P ↔ IsConnectedSum A B P :=
  ⟨fun ⟨_, hK, h⟩ => isConnectedSum_of_homeomorphic_right h (homeomorphic_symm hK),
    fun h => ⟨B, homeomorphic_refl B, h⟩⟩

/-- **Property.**  The order of two summands does not matter. -/
theorem isIteratedConnectedSum_pair_comm :
    IsIteratedConnectedSum [A, B] P ↔ IsIteratedConnectedSum [B, A] P := by
  simp only [isIteratedConnectedSum_pair]
  exact ⟨isConnectedSum_symm, isConnectedSum_symm⟩

/-- **Property.**  The notion only depends on the oriented homeomorphism type of the sum. -/
theorem isIteratedConnectedSum_of_homeomorphic :
    ∀ {L : List (OrientedManifold.{0} n)}, IsIteratedConnectedSum L P → P.Homeomorphic P' →
      IsIteratedConnectedSum L P'
  | [], ⟨e⟩, ⟨f, _⟩ => ⟨f.symm.trans e⟩
  | [_], h, h' => homeomorphic_trans h h'
  | _ :: _ :: _, ⟨K, hK, h⟩, h' => ⟨K, hK, isConnectedSum_of_homeomorphic h h'⟩

/-- **Property.**  An iterated sum of compact manifolds is compact. -/
theorem compactSpace_of_isIteratedConnectedSum :
    ∀ {L : List (OrientedManifold.{0} n)} {P : OrientedManifold.{0} n},
      IsIteratedConnectedSum L P → (∀ N ∈ L, CompactSpace N.carrier) → CompactSpace P.carrier
  | [], _, ⟨e⟩, _ => e.symm.compactSpace
  | [N], _, ⟨f, _⟩, hL => by
    have := hL N List.mem_cons_self
    exact f.compactSpace
  | N :: N' :: L, _, ⟨K, hK, h⟩, hL => by
    have := hL N List.mem_cons_self
    have := compactSpace_of_isIteratedConnectedSum hK fun M hM =>
      hL M (List.mem_cons_of_mem _ hM)
    exact compactSpace_of_isConnectedSum h

/-- **Non-example.**  Euclidean space of positive dimension is no iterated sum of compact
manifolds, in particular none of spheres and not the sum of none. -/
theorem not_isIteratedConnectedSum_euclidean [NeZero n] {L : List (OrientedManifold.{0} n)}
    (hL : ∀ N ∈ L, CompactSpace N.carrier) (hP : Nonempty (P.carrier ≃ₜ EuclideanSpace ℝ (Fin n))) :
    ¬ IsIteratedConnectedSum L P := by
  obtain ⟨p⟩ := hP
  intro h
  have := compactSpace_of_isIteratedConnectedSum h hL
  have := p.compactSpace
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))).noncompact_univ isCompact_univ

/-- **Value.**  Any number of oriented spheres add up to the sphere, none of them included. -/
theorem isIteratedConnectedSum_replicate_sphere
    (hS : IsTopologicalManifold n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (o : Orientation n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    ∀ r : ℕ, IsIteratedConnectedSum (List.replicate r (⟨_, hS, o⟩ : OrientedManifold.{0} n))
      ⟨_, hS, o⟩
  | 0 => ⟨Homeomorph.refl _⟩
  | 1 => homeomorphic_refl _
  | r + 2 => ⟨_, isIteratedConnectedSum_replicate_sphere hS o (r + 1), isConnectedSum_sphere hS o⟩

/-- **Value.**  Two spheres and a Euclidean space add up to the Euclidean space. -/
theorem isIteratedConnectedSum_spheres_euclidean (n : ℕ) [NeZero n] :
    ∃ E S : OrientedManifold.{0} n, Nonempty (E.carrier ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsIteratedConnectedSum [S, S, E] E ∧ IsIteratedConnectedSum [S, E, S] E ∧
      IsIteratedConnectedSum [E, S, S] E ∧ IsIteratedConnectedSum [E, S] E := by
  obtain ⟨E, S, hE, hS, h, h'⟩ := exists_euclidean_sphere_pair n
  exact ⟨E, S, hE, hS, ⟨E, ⟨E, homeomorphic_refl E, isConnectedSum_symm h⟩, isConnectedSum_symm h⟩,
    ⟨E, ⟨S, homeomorphic_refl S, h⟩, isConnectedSum_symm h⟩,
    ⟨S, ⟨S, homeomorphic_refl S, h'⟩, h⟩, isIteratedConnectedSum_pair.2 h⟩

/-- **Value.**  Two Euclidean spaces, with or without a further sphere, add up to Euclidean space
minus a point: a sum of two summands other than the sphere. -/
theorem exists_isIteratedConnectedSum_punctured (n : ℕ) [NeZero n] :
    ∃ A B S P : OrientedManifold.{0} n,
      Nonempty (A.carrier ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (B.carrier ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      Nonempty (P.carrier ≃ₜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) ∧
      IsIteratedConnectedSum [A, B] P ∧ IsIteratedConnectedSum [A, B, S] P := by
  obtain ⟨A, B, P, hA, ⟨b⟩, hP, h⟩ := exists_isConnectedSum_punctured n
  obtain ⟨S, ⟨s⟩⟩ := exists_oriented_sphere n
  have := B.t2Space
  have := S.t2Space
  obtain ⟨oB, hoB⟩ := exists_orientation_preservesOn b.symm.isOpenEmbedding B.orientation
  obtain ⟨oS, -⟩ := exists_orientation_preservesOn s.symm.isOpenEmbedding S.orientation
  have hS := S.isTopologicalManifold.of_homeomorph s
  have hB : (⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, oB⟩ :
      OrientedManifold.{0} n).Homeomorphic B := ⟨b.symm, hoB⟩
  have hBS := isConnectedSum_of_homeomorphic_left
    (isConnectedSum_of_homeomorphic (isConnectedSum_euclidean_sphere hS oS oB) hB) hB
  exact ⟨A, B, ⟨_, hS, oS⟩, P, hA, ⟨b⟩, ⟨Homeomorph.refl _⟩, hP,
    isIteratedConnectedSum_pair.2 h, B, isIteratedConnectedSum_pair.2 hBS, h⟩

/-- **Non-example.**  A positive point is not the iterated sum of a single negative point. -/
theorem not_isIteratedConnectedSum_singleton_neg
    {o o₁ : Orientation 0 (EuclideanSpace ℝ (Fin 0))}
    (ho : ∀ x, (o₁.toFun x).val = -(o.toFun x).val) :
    ¬ IsIteratedConnectedSum
      [(⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, o⟩ : OrientedManifold.{0} 0)]
      ⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, o₁⟩ :=
  not_homeomorphic_point_neg ho

/-- In dimension zero two single points have no iterated sum, as they have no connected sum. -/
theorem not_isIteratedConnectedSum_points {M N P : OrientedManifold.{0} 0} [Subsingleton M.carrier]
    [Subsingleton N.carrier] : ¬ IsIteratedConnectedSum [M, N] P :=
  fun h => not_isConnectedSum_points (isIteratedConnectedSum_pair.1 h)

end Iterated

section Laws

variable {n : ℕ} {P : OrientedManifold.{0} n} {L L' : List (OrientedManifold.{0} n)}

/-- **Property (brackets).**  From dimension two on, a sum of a list `L ++ L'` of connected
manifolds is a connected sum of a sum of `L` and a sum of `L'`, for empty lists too. -/
theorem isIteratedConnectedSum_iff_exists_append (hn : 1 < n)
    (hc : ∀ N ∈ L ++ L', ConnectedSpace N.carrier) :
    IsIteratedConnectedSum (L ++ L') P ↔
      ∃ A B, IsIteratedConnectedSum L A ∧ IsIteratedConnectedSum L' B ∧ IsConnectedSum A B P :=
  isIteratedConnectedSum_append_iff hn hc

/-- **Property (order).**  From dimension two on, the order of the summands does not matter. -/
theorem isIteratedConnectedSum_iff_of_perm (hn : 1 < n) (h : L.Perm L')
    (hc : ∀ N ∈ L, ConnectedSpace N.carrier) :
    IsIteratedConnectedSum L P ↔ IsIteratedConnectedSum L' P :=
  have : NeZero n := ⟨by omega⟩
  ⟨IsIteratedConnectedSum.perm hn h hc,
    IsIteratedConnectedSum.perm hn h.symm fun N hN => hc N (h.mem_iff.2 hN)⟩

/-- **Property (existence).**  Closed connected oriented manifolds of dimension at least two have an
iterated sum, and every such sum is closed and connected. -/
theorem exists_isIteratedConnectedSum_closed (hn : 1 < n)
    (hL : ∀ N ∈ L, IsClosedManifold n N.carrier ∧ ConnectedSpace N.carrier) :
    (∃ P, IsIteratedConnectedSum L P) ∧ ∀ P, IsIteratedConnectedSum L P →
      IsClosedManifold n P.carrier ∧ ConnectedSpace P.carrier := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · by_cases h : L = []
    · subst h
      exact exists_oriented_sphere n
    · obtain ⟨P, -, hP⟩ := exists_isIteratedConnectedSum h fun N hN =>
        have := (hL N hN).2
        inferInstance
      exact ⟨P, hP⟩
  · intro P h
    refine ⟨?_, h.connectedSpace hn fun N hN => (hL N hN).2⟩
    induction L generalizing P with
    | nil => exact (isClosedManifold_sphere n).of_homeomorph h.some.symm
    | cons N L ih =>
      have := (hL N List.mem_cons_self).2
      obtain ⟨K, hK, hP⟩ := (isIteratedConnectedSum_cons_iff hn).1 h
      exact isClosedManifold_of_isConnectedSum hP (hL N List.mem_cons_self).1
        (ih (fun M hM => hL M (List.mem_cons_of_mem _ hM)) K hK)

/-- `P` arises from `N` when the manifolds of a list are added to it one after the other, each by
the gluing of the source: `P = (⋯((N # N₁) # N₂) ⋯) # N_r`. -/
def IsSuccessiveGluing [NeZero n] :
    List (OrientedManifold.{0} n) → OrientedManifold.{0} n → OrientedManifold.{0} n → Prop
  | [], N, P => N.Homeomorphic P
  | N' :: L, N, P => ∃ K, IsBallGluing N N' K ∧ IsSuccessiveGluing L K P

/-- **Agreement with the source.**  From dimension two on, and so for the compact oriented
3-manifolds of the source, `P` is a sum `N # N₁ # ⋯ # N_r` of connected manifolds exactly when it
arises from `N` by gluing in `N₁, …, N_r` along boundaries of balls, one after the other. -/
theorem isIteratedConnectedSum_iff_isSuccessiveGluing [NeZero n] (hn : 1 < n)
    {N : OrientedManifold.{0} n} (hL : ∀ M ∈ N :: L, ConnectedSpace M.carrier) :
    IsIteratedConnectedSum (N :: L) P ↔ IsSuccessiveGluing L N P := by
  induction L generalizing N with
  | nil => exact Iff.rfl
  | cons N' L ih =>
    have := hL N (by simp)
    have := hL N' (by simp)
    have key : IsIteratedConnectedSum (N :: N' :: L) P ↔
        ∃ K, IsConnectedSum N N' K ∧ IsIteratedConnectedSum (K :: L) P := by
      refine (isIteratedConnectedSum_append_iff (L := [N, N']) hn hL).trans ⟨?_, ?_⟩
      · rintro ⟨A, B, hA, hB, h⟩
        have hA := isIteratedConnectedSum_pair.1 hA
        have := hA.nonempty
        exact ⟨A, hA, (isIteratedConnectedSum_cons_iff hn).2 ⟨B, hB, h⟩⟩
      · rintro ⟨K, hK, h⟩
        have := hK.nonempty
        obtain ⟨B, hB, h⟩ := (isIteratedConnectedSum_cons_iff hn).1 h
        exact ⟨K, B, isIteratedConnectedSum_pair.2 hK, hB, h⟩
    rw [key]
    refine exists_congr fun K => ?_
    rw [isConnectedSum_iff_gluing]
    refine and_congr_right fun hK => ih fun M hM => ?_
    rcases List.mem_cons.1 hM with rfl | hM
    · exact (isConnectedSum_iff_gluing.2 hK).connectedSpace hn
    · exact hL M (by simp [hM])

/-- **Example (a closed prime decomposition).**  The sum `T³ # (S¹ × S²) # T³` exists.  It is closed
and connected and not prime, whereas its three summands are prime and no spheres. -/
theorem exists_isIteratedConnectedSum_primes :
    ∃ T Q P : OrientedManifold.{0} 3, Nonempty (T.carrier ≃ₜ (Circle × Circle) × Circle) ∧
      Nonempty (Q.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ N ∈ [T, Q, T], IsPrime N ∧
        ¬ Nonempty (N.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsIteratedConnectedSum [T, Q, T] P ∧ IsClosedManifold 3 P.carrier ∧
      ConnectedSpace P.carrier ∧ ¬ IsPrime P := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, ⟨t⟩⟩ := exists_oriented_torus
  obtain ⟨Q, ⟨q⟩, hQ⟩ := exists_isPrime_circle_prod_sphere
  have hT := isPrime_of_homeomorph_torus t
  have hTc := hT.1
  have hQc := hQ.1
  have hTs : ¬ SimplyConnectedSpace T.carrier := fun _ =>
    Circle.not_simplyConnectedSpace_prod _ t.symm.toHomotopyEquiv.simplyConnectedSpace
  have hQs : ¬ SimplyConnectedSpace Q.carrier := fun _ =>
    Circle.not_simplyConnectedSpace_prod _
      ((Homeomorph.prodComm _ _).trans q.symm).toHomotopyEquiv.simplyConnectedSpace
  have hT' := isClosedManifold_threeTorus.of_homeomorph t.symm
  have hQ' := (isClosedManifold_circle.prod (isClosedManifold_sphere 2)).of_homeomorph q.symm
  obtain ⟨⟨P, hP⟩, h⟩ := exists_isIteratedConnectedSum_closed (L := [T, Q, T]) (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨⟨hT', hTc⟩, ⟨hQ', hQc⟩, ⟨hT', hTc⟩, by simp⟩)
  refine ⟨T, Q, P, ⟨t⟩, ⟨q⟩, ?_, hP, (h P hP).1, (h P hP).2, ?_⟩
  · have key {N : OrientedManifold.{0} 3} (hN : ¬ SimplyConnectedSpace N.carrier) :
        ¬ Nonempty (N.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun ⟨e⟩ =>
      hN e.toHomotopyEquiv.simplyConnectedSpace
    simp only [List.forall_mem_cons]
    exact ⟨⟨hT, key hTs⟩, ⟨hQ, key hQs⟩, ⟨hT, key hTs⟩, by simp⟩
  · obtain ⟨K, hK, hP⟩ := hP
    have hK := isIteratedConnectedSum_pair.1 hK
    have := hK.connectedSpace (by norm_num)
    exact not_isPrime_of_isConnectedSum hTs (fun hs =>
      hQs ((simplyConnectedSpace_iff_of_isConnectedSum (by norm_num) hK).1 hs).1) hP

end Laws

section FundamentalGroup

open Monoid

/-- The free product of `k + 1` groups is that of the first and of the free product of the
others. -/
theorem nonempty_coprodI_succ_mulEquiv {k : ℕ} (G : Fin (k + 1) → Type*) [∀ i, Group (G i)] :
    Nonempty (CoprodI G ≃* Coprod (G 0) (CoprodI fun i : Fin k => G i.succ)) := by
  refine ⟨MonoidHom.toMulEquiv
    (CoprodI.lift (Fin.cases Coprod.inl fun i =>
      Coprod.inr.comp (CoprodI.of (M := fun i : Fin k => G i.succ) (i := i))))
    (Coprod.lift (CoprodI.of (M := G)) (CoprodI.lift fun i => CoprodI.of (M := G) (i := i.succ)))
    (CoprodI.ext_hom _ _ fun i => ?_) (Coprod.hom_ext ?_ (CoprodI.ext_hom _ _ fun i => ?_))⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> ext <;> simp
  · ext; simp
  · ext; simp

variable {n : ℕ}

/-- **Property.**  From dimension three on, the fundamental group of an iterated sum of connected
manifolds is the free product of the fundamental groups of the summands. -/
theorem nonempty_coprodI_mulEquiv_of_isIteratedConnectedSum (hn : 2 < n) :
    ∀ {L : List (OrientedManifold.{0} n)} {P : OrientedManifold.{0} n},
      IsIteratedConnectedSum L P → (∀ N ∈ L, ConnectedSpace N.carrier) →
      ∀ (x : ∀ i : Fin L.length, (L.get i).carrier) (z : P.carrier),
        Nonempty (CoprodI (fun i => FundamentalGroup (L.get i).carrier (x i)) ≃*
          FundamentalGroup P.carrier z)
  | [], P, ⟨e⟩, _, x, z => by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := n) (by omega)
    have := e.toHomotopyEquiv.simplyConnectedSpace
    have : Subsingleton (CoprodI fun i =>
        FundamentalGroup (([] : List (OrientedManifold.{0} n)).get i).carrier (x i)) :=
      subsingleton_of_forall_eq 1 fun a => by
        induction a using CoprodI.induction_on with
        | one => rfl
        | of i _ => exact i.elim0
        | mul a b ha hb => rw [ha, hb, mul_one]
    have := uniqueOfSubsingleton (1 : FundamentalGroup P.carrier z)
    have := uniqueOfSubsingleton (1 : CoprodI fun i =>
      FundamentalGroup (([] : List (OrientedManifold.{0} n)).get i).carrier (x i))
    exact ⟨MulEquiv.ofUnique⟩
  | N :: L, P, h, hL, x, z => by
    have := hL N List.mem_cons_self
    have hL' : ∀ M ∈ L, ConnectedSpace M.carrier := fun M hM => hL M (List.mem_cons_of_mem _ hM)
    obtain ⟨K, hK, h⟩ := (isIteratedConnectedSum_cons_iff (by omega)).1 h
    have := hK.connectedSpace (by omega) hL'
    obtain ⟨y⟩ := (inferInstance : Nonempty K.carrier)
    obtain ⟨e⟩ := nonempty_coprodI_mulEquiv_of_isIteratedConnectedSum hn hK hL'
      (fun i => x i.succ) y
    obtain ⟨e₁⟩ := nonempty_coprodI_succ_mulEquiv fun i =>
      FundamentalGroup ((N :: L).get i).carrier (x i)
    obtain ⟨e₂⟩ := nonempty_coprod_mulEquiv_of_isConnectedSum hn h (x 0) y z
    exact ⟨e₁.trans ((MulEquiv.coprodCongr (MulEquiv.refl _) e).trans e₂)⟩

/-- The product of a circle and a 2-sphere is connected. -/
theorem connectedSpace_of_circle_prod_sphere {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ConnectedSpace X :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  e.symm.surjective.connectedSpace e.symm.continuous

/-- **Value.**  The fundamental group of a sum of `r` copies of `S¹ × S²` is free of rank `r`. -/
theorem nonempty_freeGroup_mulEquiv_of_circle_prod_sphere {L : List (OrientedManifold.{0} 3)}
    (hL : ∀ N ∈ L, Nonempty (N.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {P : OrientedManifold.{0} 3} (h : IsIteratedConnectedSum L P) (z : P.carrier) :
    Nonempty (FreeGroup (Fin L.length) ≃* FundamentalGroup P.carrier z) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
  have hc : ∀ N ∈ L, ConnectedSpace N.carrier := fun N hN =>
    connectedSpace_of_circle_prod_sphere (hL N hN).some
  have x : ∀ i : Fin L.length, (L.get i).carrier := fun i =>
    have := hc _ (L.get_mem i)
    Classical.arbitrary _
  obtain ⟨e⟩ := nonempty_coprodI_mulEquiv_of_isIteratedConnectedSum (by norm_num) h hc x z
  have b (i : Fin L.length) : FreeGroupBasis Unit (FundamentalGroup (L.get i).carrier (x i)) :=
    let f := (hL _ (L.get_mem i)).some
    ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective f (x i))).trans
      ((FundamentalGroup.circleProdEquiv (f (x i)).1 (f (x i)).2).trans
        FreeGroup.mulEquivIntOfUnique.symm)⟩
  exact ⟨((CoprodI.FreeGroupBasis.coprodI b).reindex (Equiv.sigmaPUnit _)).repr.symm.trans e⟩

/-- **Non-example.**  A sum of copies of `S¹ × S²` determines their number: no manifold is a sum of
`r` and of `s ≠ r` copies. -/
theorem length_eq_of_circle_prod_sphere {L L' : List (OrientedManifold.{0} 3)}
    (hL : ∀ N ∈ L ++ L', Nonempty (N.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {P : OrientedManifold.{0} 3} (h : IsIteratedConnectedSum L P)
    (h' : IsIteratedConnectedSum L' P) : L.length = L'.length := by
  have := h.connectedSpace (by norm_num) fun N hN =>
    connectedSpace_of_circle_prod_sphere (hL N (List.mem_append_left _ hN)).some
  obtain ⟨z⟩ := (inferInstance : Nonempty P.carrier)
  obtain ⟨e⟩ := nonempty_freeGroup_mulEquiv_of_circle_prod_sphere
    (fun N hN => hL N (List.mem_append_left _ hN)) h z
  obtain ⟨e'⟩ := nonempty_freeGroup_mulEquiv_of_circle_prod_sphere
    (fun N hN => hL N (List.mem_append_right _ hN)) h' z
  simpa using Fintype.card_congr (Equiv.ofFreeGroupEquiv (e.trans e'.symm))

end FundamentalGroup

end TopManifold

import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Germs
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldLocal

/-!
# Fundamental chains of manifolds with boundary

A generator chosen at every point of a manifold with boundary differs from the local generators
near each point by signs, whose changes along short paths form a one-cocycle modulo two. When
that is a coboundary, correcting the choices by it makes them locally coherent, and they glue to
one chain with boundary in the boundary of the manifold that is a local generator everywhere.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_fundamentalChain`
* `Canon.IsTopologicalManifoldWithBoundary.exists_fundamentalChain_coeff`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {B : Set X} {m : ℕ}

/-- The sign of a unit of the integers modulo two. -/
def orientationBit (u : ℤ) : ZMod 2 := if u = 1 then 0 else 1

lemma orientationBit_add_orientationBit {a b c d : ℤ} (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (hd : d * d = 1) (h : a * c = b * d) :
    orientationBit a + orientationBit b = orientationBit c + orientationBit d := by
  have key : ∀ a ∈ ({1, -1} : Finset ℤ), ∀ b ∈ ({1, -1} : Finset ℤ),
      ∀ c ∈ ({1, -1} : Finset ℤ), ∀ d ∈ ({1, -1} : Finset ℤ), a * c = b * d →
        orientationBit a + orientationBit b = orientationBit c + orientationBit d := by decide
  have mem : ∀ {x : ℤ}, x * x = 1 → x ∈ ({1, -1} : Finset ℤ) := fun hx ↦ by
    simpa using Int.eq_one_or_neg_one_of_mul_eq_one hx
  exact key a (mem ha) b (mem hb) c (mem hc) d (mem hd) h

/-- A chain is a cycle on every set when it is one on the whole space, and that means that its
boundary lies in the second member. -/
lemma isRelCycle_univ_iff {c : TwistedChains X R (m + 1)} :
    IsRelCycle B univ c ↔ chainBoundary X R m c ∈ twistedWithin R B m := by
  rw [IsRelCycle, awayChains, compl_univ, twistedWithin_empty, bot_sup_eq]

/-- Two generators at a point differ by a sign. -/
lemma IsLocalGenerator.exists_sign {x : X} {g g' : TwistedChains X ℤ (m + 1)}
    (hg : IsLocalGenerator B x g) (hg' : IsLocalGenerator B x g') :
    ∃ u : ℤ, u * u = 1 ∧ IsRelNull B {x} (g - u • g') := by
  obtain ⟨a, ha⟩ := hg'.exists_smul g hg.isRelCycle
  obtain ⟨b, hb⟩ := hg.exists_smul g' hg'.isRelCycle
  refine ⟨a, Int.isUnit_mul_self (IsUnit.of_mul_eq_one b ?_), ha⟩
  have h := hg.eq_zero (1 - a * b) ?_
  · linarith
  · have := ha.add (hb.smul a)
    convert this using 1
    rw [sub_smul, one_smul, mul_smul, smul_sub]
    abel

/-- A generator times a sign is a generator. -/
lemma IsLocalGenerator.smul_sign {x : X} {g : TwistedChains X ℤ (m + 1)}
    (hg : IsLocalGenerator B x g) {u : ℤ} (hu : u * u = 1) :
    IsLocalGenerator B x (u • g) := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with rfl | rfl
  · rwa [one_smul]
  refine ⟨?_, fun z hz ↦ ?_, fun a ha ↦ neg_eq_zero.1 (hg.eq_zero (-a) ?_)⟩
  · rw [IsRelCycle, map_smul]
    exact Submodule.smul_mem _ _ hg.isRelCycle
  · obtain ⟨a, ha⟩ := hg.exists_smul z hz
    exact ⟨-a, by simpa using ha⟩
  · simpa using ha

/-- Multiples of a local generator are unique. -/
lemma IsLocalGenerator.eq_of_isRelNull_sub {x : X} {g c : TwistedChains X R (m + 1)}
    (hg : IsLocalGenerator B x g) {a b : R} (ha : IsRelNull B {x} (c - a • g))
    (hb : IsRelNull B {x} (c - b • g)) : a = b := by
  refine sub_eq_zero.1 (hg.eq_zero _ ?_)
  convert hb.sub ha using 1
  rw [sub_smul]
  abel

namespace IsTopologicalManifoldWithBoundary

variable (hX : IsTopologicalManifoldWithBoundary (m + 2) X)
include hX

/-- A compact manifold with boundary on which every one-cocycle modulo two is a coboundary has an
integral chain with boundary in its boundary that is a local generator at every point. -/
theorem exists_fundamentalChain [CompactSpace X]
    (h1 : ∀ φ : SingularSimplex X 1 → ZMod 2, (EdgeTwist.trivial X (ZMod 2)).coboundary 1 φ = 0 →
      ∃ ψ, (EdgeTwist.trivial X (ZMod 2)).coboundary 0 ψ = φ) :
    ∃ μ : TwistedChains X ℤ (m + 2),
      chainBoundary X ℤ (m + 1) μ ∈ twistedWithin ℤ (manifoldBoundary (m + 2) X) (m + 1) ∧
      ∀ x, IsLocalGenerator (manifoldBoundary (m + 2) X) x μ := by
  classical
  have := hX.t2Space
  set B := manifoldBoundary (m + 2) X
  have hex : ∀ x : X, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ g : TwistedChains X ℤ (m + 2),
      IsRelCycle B N g ∧ ∀ y ∈ N, IsLocalGenerator B y g := fun x ↦ by
    obtain ⟨N, hN, g, hg, hgen⟩ := hX.exists_nhds_isLocalGenerator x
    obtain ⟨U, hUN, hU, hxU⟩ := mem_nhds_iff.1 hN
    exact ⟨U, hU, hxU, g, hg.mono hUN, fun y hy ↦ hgen y (hUN hy)⟩
  choose N hNo hxN g hg hgen using hex
  let γ : X → TwistedChains X ℤ (m + 2) := fun y ↦ g y
  have hγ : ∀ y, IsLocalGenerator B y (γ y) := fun y ↦ hgen y y (hxN y)
  have hu' : ∀ x y, ∃ u : ℤ, y ∈ N x → u * u = 1 ∧ IsRelNull B {y} (g x - u • γ y) :=
      fun x y ↦ by
    by_cases hy : y ∈ N x
    · exact ((hgen x y hy).exists_sign (hγ y)).imp fun u hu _ ↦ hu
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose u hu using hu'
  have hloc : ∀ x x' y, y ∈ N x → y ∈ N x' →
      ∀ᶠ z in 𝓝 y, u x z * u x' z = u x y * u x' y := fun x x' y hy hy' ↦ by
    obtain ⟨a, -, hga⟩ := (hgen x y hy).exists_sign (hgen x' y hy')
    obtain ⟨W, hW, hyW, hgW⟩ := hga.exists_isOpen
    have key : ∀ z, z ∈ N x → z ∈ N x' → z ∈ W → u x z * u x' z = a := fun z hz hz' hzW ↦ by
      obtain ⟨-, h⟩ := hu x z hz
      obtain ⟨hs', h'⟩ := hu x' z hz'
      have h2 : IsRelNull B {z} (g x - (a * u x' z) • γ z) := by
        have := (hgW.mono (singleton_subset_iff.2 hzW)).add (h'.smul a)
        rwa [smul_sub, smul_smul, sub_add_sub_cancel] at this
      rw [(hγ z).eq_of_isRelNull_sub h h2, mul_assoc, hs', mul_one]
    filter_upwards [(hNo x).mem_nhds hy, (hNo x').mem_nhds hy',
      hW.mem_nhds (singleton_subset_iff.1 hyW)] with z hz hz' hzW
    rw [key z hz hz' hzW, key y hy hy' (singleton_subset_iff.1 hyW)]
  let c : SingularSimplex X 1 → ZMod 2 := fun σ ↦
    if h : ∃ x, range σ ⊆ N x then
      orientationBit (u h.choose (σ (simplexVertex 0))) +
        orientationBit (u h.choose (σ (simplexVertex 1)))
    else 0
  have hc : ∀ (σ : SingularSimplex X 1) x, range σ ⊆ N x →
      c σ = orientationBit (u x (σ (simplexVertex 0))) +
        orientationBit (u x (σ (simplexVertex 1))) := by
    intro σ x hσ
    have h : ∃ x, range σ ⊆ N x := ⟨x, hσ⟩
    have hσ' := h.choose_spec
    simp only [c, dif_pos h]
    have hconst : IsLocallyConstant fun t ↦ u h.choose (σ t) * u x (σ t) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦
        σ.continuous.continuousAt.eventually (hloc _ _ _ (hσ' ⟨t, rfl⟩) (hσ ⟨t, rfl⟩))
    exact orientationBit_add_orientationBit (hu _ _ (hσ' ⟨_, rfl⟩)).1 (hu _ _ (hσ' ⟨_, rfl⟩)).1
      (hu _ _ (hσ ⟨_, rfl⟩)).1 (hu _ _ (hσ ⟨_, rfl⟩)).1
      (hconst.apply_eq_of_preconnectedSpace _ _)
  have hd : (EdgeTwist.trivial X (ZMod 2)).coboundary 1 c ∈
      locallyZero (ZMod 2) (ContinuousMap.id X) univ 2 := by
    refine fun x _ ↦ ⟨N x, (hNo x).mem_nhds (hxN x), fun τ hτ ↦ ?_⟩
    rw [ContinuousMap.id_comp] at hτ
    have hface : ∀ i : Fin 3, range (τ.face i) ⊆ N x := fun i ↦
      (range_comp_subset_range _ τ).trans hτ
    have hv : ∀ (i : Fin 3) (j : Fin 2),
        τ.face i (simplexVertex j) = τ (simplexVertex (i.succAbove j)) := fun i j ↦ by
      simp [SingularSimplex.face, simplexVertex]
    simp [EdgeTwist.coboundary_apply, trivial_height, Fin.sum_univ_three, hc _ x (hface _), hv,
      CharTwo.neg_eq, Fin.succAbove]
    ring_nf
    simp [CharTwo.two_eq_zero]
  obtain ⟨φ, hφ, hcφ⟩ := (EdgeTwist.trivial X (ZMod 2)).exists_cocycle_sub_mem_locallyZero
    (K := univ) (fun _ ↦ trivial) hd
  obtain ⟨ψ, hψ⟩ := h1 φ hφ
  let h : X → ZMod 2 := fun y ↦ ψ (ContinuousMap.const _ y)
  let v : X → ℤ := fun y ↦ if h y = 0 then 1 else -1
  have hv : ∀ y, v y * v y = 1 ∧ orientationBit (v y) = h y := fun y ↦ by
    simp only [v]
    generalize h y = t
    rcases (show t = 0 ∨ t = 1 by revert t; decide) with rfl | rfl <;> simp [orientationBit]
  have hδ : ∀ σ : SingularSimplex X 1,
      φ σ = h (σ (simplexVertex 0)) + h (σ (simplexVertex 1)) := fun σ ↦ by
    rw [← hψ]
    simp [EdgeTwist.coboundary_apply, trivial_height, Fin.sum_univ_two, face_eq_const, h,
      CharTwo.neg_eq]
    ring
  have habove : ∀ L, IsCompact L → L ⊆ (univ : Set X) → IsRelAcyclicAbove ℤ B L (m + 1 + 1) :=
    fun L hL _ ↦ hX.isRelAcyclicAbove_compact hL le_rfl
  have hlocal : ∀ x ∈ (univ : Set X), ∃ V ∈ 𝓝 x, ∃ c, IsRelCycle B V c ∧
      ∀ y ∈ V, y ∈ (univ : Set X) → IsRelNull B {y} (c - v y • γ y) := by
    intro x _
    obtain ⟨U, hU, hUc⟩ := hcφ x trivial
    obtain ⟨V, hVU, hV, hxV, hconv⟩ := hX.hasConvexNhds x (U ∩ N x)
      (inter_mem hU ((hNo x).mem_nhds (hxN x)))
    have := hconv.contractibleSpace ⟨x, hxV⟩
    refine ⟨V, hV.mem_nhds hxV, (u x x * v x) • g x, ?_, fun y hy _ ↦ ?_⟩
    · rw [IsRelCycle, map_smul]
      exact Submodule.smul_mem _ _ ((hg x).mono (hVU.trans inter_subset_right))
    let p := (PathConnectedSpace.somePath (⟨x, hxV⟩ : V) ⟨y, hy⟩).map continuous_subtype_val
    let σ : SingularSimplex X 1 := pathSimplex p.toContinuousMap
    have hσV : range σ ⊆ V := by
      rintro _ ⟨t, rfl⟩
      exact Subtype.prop _
    have hσ0 : σ (simplexVertex 0) = x := by
      simp [σ, pathSimplex, simplexVertex]
    have hσ1 : σ (simplexVertex 1) = y := by
      simp [σ, pathSimplex, simplexVertex]
    have e : orientationBit (u x x) + orientationBit (u x y) =
        orientationBit (v x) + orientationBit (v y) := by
      have := hUc σ (by rw [ContinuousMap.id_comp]; exact hσV.trans (hVU.trans inter_subset_left))
      rw [Pi.sub_apply, sub_eq_zero, hc σ x (hσV.trans (hVU.trans inter_subset_right)), hδ, hσ0,
        hσ1, ← (hv x).2, ← (hv y).2] at this
      exact this
    obtain ⟨hsx, -⟩ := hu x x (hxN x)
    obtain ⟨hsy, hy'⟩ := hu x y (hVU hy).2
    have hprod : u x x * v x * u x y = v y := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hsx with h₁ | h₁ <;>
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hsy with h₂ | h₂ <;>
        rcases Int.eq_one_or_neg_one_of_mul_eq_one (hv x).1 with h₃ | h₃ <;>
        rcases Int.eq_one_or_neg_one_of_mul_eq_one (hv y).1 with h₄ | h₄ <;>
        simp [h₁, h₂, h₃, h₄, orientationBit] at e ⊢
    have := hy'.smul (u x x * v x)
    rwa [smul_sub, smul_smul, hprod] at this
  obtain ⟨μ, hμ, hμs⟩ := exists_isRelCycle_of_local isCompact_univ (fun y ↦ v y • γ y) hlocal
    habove
  exact ⟨μ, isRelCycle_univ_iff.1 hμ, fun x ↦ ((hγ x).smul_sign (hv x).1).of_isRelNull_sub
    (by simpa using (hμs x trivial).smul (-1))⟩

/-- The fundamental chain with any coefficients. -/
theorem exists_fundamentalChain_coeff [CompactSpace X]
    (h1 : ∀ φ : SingularSimplex X 1 → ZMod 2, (EdgeTwist.trivial X (ZMod 2)).coboundary 1 φ = 0 →
      ∃ ψ, (EdgeTwist.trivial X (ZMod 2)).coboundary 0 ψ = φ) (R : Type) [CommRing R] :
    ∃ μ : TwistedChains X R (m + 2),
      chainBoundary X R (m + 1) μ ∈ twistedWithin R (manifoldBoundary (m + 2) X) (m + 1) ∧
      ∀ x, IsLocalGenerator (manifoldBoundary (m + 2) X) x μ := by
  obtain ⟨μ, hμ, hgen⟩ := hX.exists_fundamentalChain h1
  refine ⟨mapCoeffs (Int.castRingHom R) (m + 2) μ, ?_,
    fun x ↦ hX.mapCoeffs_isLocalGenerator (hgen x)⟩
  rw [← mapCoeffs_chainBoundary]
  exact mapCoeffs_mem_within _ hμ

end IsTopologicalManifoldWithBoundary

end Canon

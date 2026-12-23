/-
Word lengths and walls in genus two.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardNecklace
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.SurfaceTypeGroup
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Surface.ConjugacyProblem.Proofs.Setting
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Steps

/-!
# Word lengths and walls over a necklace

The surface of genus 2 has a necklace of six circles, and a marking of it identifies the deck
transformations of the universal covering with the surface group.  By the descent along tiles the
word length of a deck transformation and the number of walls between a place and its translate
bound each other linearly.  With the shift of orbits this bounds linearly, with some constant, a
conjugator of two conjugate elements up to a power of the first.

## Main results

* `NormalSurfaces.Conjugacy.exists_genusTwo_necklace`: the covering, the necklace and the marking.
* `NormalSurfaces.Conjugacy.exists_length_walls`: lengths against walls.
* `NormalSurfaces.Conjugacy.exists_genusTwo_conjugator`: conjugators in genus 2.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ}

/-- Powers are as long as their exponents times the length. -/
theorem HasLengthLE.zpow {x : SurfaceGroup G} {N : ℕ} (hx : HasLengthLE x N) (k : ℤ) :
    HasLengthLE (x ^ k) (k.natAbs * N) := by
  have hn : ∀ j : ℕ, HasLengthLE (x ^ j) (j * N) := fun j => by
    induction j with
    | zero => rw [pow_zero]; exact hasLengthLE_one _
    | succ j ih => rw [pow_succ]; exact (ih.mul hx).mono (by rw [Nat.succ_mul])
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Int.natAbs_natCast]
    exact hn j
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact (hn j).inv

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → F}

/-- **Lengths against walls.**  Over a necklace, a marking of the deck transformations makes word
lengths and numbers of walls between a place and its translates linearly bound each other. -/
theorem exists_length_walls [NeZero n] (N : Necklace F n) (hp : IsCoveringMap p)
    (hsurj : Surjective p) (ψ : deckTransformations p ≃* SurfaceGroup G) :
    ∃ (o : Place N p) (K : ℕ), ∀ g : deckTransformations p,
      HasLengthLE (ψ g) (K * (sepWalls (N.family hp) o.1 (g • o.1)).ncard) ∧
        ∀ L, HasLengthLE (ψ g) L → (sepWalls (N.family hp) o.1 (g • o.1)).ncard ≤ K * L := by
  classical
  obtain ⟨o, S, hS⟩ := exists_steps N hp hsurj
  choose ℓ hℓ using fun x : deckTransformations p => show ∃ L, HasLengthLE (ψ x) L from by
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (ψ x)
    obtain ⟨w, rfl⟩ := Quot.exists_rep w
    exact ⟨w.length, w, le_rfl, hw⟩
  let T : (Fin G × Fin 2) → deckTransformations p := fun s => ψ.symm (PresentedGroup.of s)
  let K₁ := S.sup ℓ
  let K₂ := Finset.univ.sup fun s => max (sepWalls (N.family hp) o.1 (T s • o.1)).ncard
    (sepWalls (N.family hp) o.1 ((T s)⁻¹ • o.1)).ncard
  refine ⟨o, K₁ + K₂, fun g => ⟨?_, fun L hL => ?_⟩⟩
  · obtain ⟨w, hw, rfl, hlen⟩ := hS g
    refine HasLengthLE.mono ?_ (Nat.mul_le_mul (Nat.le_add_right K₁ K₂) hlen)
    clear hlen
    induction w with
    | nil => rw [List.prod_nil, map_one]; exact hasLengthLE_one _
    | cons x w ih =>
      rw [List.prod_cons, map_mul, List.length_cons]
      exact (((hℓ x).mono (Finset.le_sup (f := ℓ) (hw x List.mem_cons_self))).mul
        (ih fun y hy => hw y (List.mem_cons_of_mem x hy))).mono (by rw [Nat.mul_succ]; omega)
  · obtain ⟨w, hw, hval⟩ := hL
    let step : (Fin G × Fin 2) × Bool → deckTransformations p := fun s =>
      bif s.2 then T s.1 else (T s.1)⁻¹
    have hprod : ψ (w.map step).prod = ψ g := by
      rw [← hval]
      clear hval hw
      induction w with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons a w ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih, ← List.singleton_append,
          ← FreeGroup.mul_mk, map_mul]
        congr 1
        obtain ⟨s, _ | _⟩ := a
        · rw [show FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ from rfl]
          simp [step, T, PresentedGroup.of]
        · rw [show FreeGroup.mk [(s, true)] = FreeGroup.of s from rfl]
          simp [step, T, PresentedGroup.of]
    have hoff : (N.family hp).proj o.1 ∉ ⋃ i, (N.family hp).set i := o.2
    have := ncard_sepWalls_prod_le (F := N.family hp) (q := o.1) (K := K₂) (w.map step)
      (fun x hx u => by
        obtain ⟨⟨s, b⟩, -, rfl⟩ := List.mem_map.1 hx
        have hu : (sepWalls (N.family hp) (u • o.1) (u • step (s, b) • o.1)).ncard =
            (sepWalls (N.family hp) o.1 (step (s, b) • o.1)).ncard :=
          ncard_sepWalls_smul (F := N.family hp) u hoff
            (by rwa [show (N.family hp).proj (step (s, b) • o.1) = p o.1 from (step (s, b)).2 _])
        refine le_of_eq_of_le ((congrArg (fun y => (sepWalls (N.family hp) (u • o.1) y).ncard)
          (mul_smul (α := deckTransformations (N.family hp).proj) u (step (s, b)) o.1)).trans hu) ?_
        have hmax := Finset.le_sup (f := fun s =>
          max (sepWalls (N.family hp) o.1 (T s • o.1)).ncard
            (sepWalls (N.family hp) o.1 ((T s)⁻¹ • o.1)).ncard) (Finset.mem_univ s)
        cases b
        · exact (le_max_right _ _).trans hmax
        · exact (le_max_left _ _).trans hmax) 1
    obtain rfl := ψ.injective hprod
    have hb : w.length * K₂ ≤ (K₁ + K₂) * L := by
      rw [mul_comm (K₁ + K₂)]
      exact Nat.mul_le_mul hw (Nat.le_add_left _ _)
    refine le_trans ?_ (this.trans (le_of_eq_of_le (congrArg (· * K₂) (List.length_map step)) hb))
    refine le_of_eq (congrArg₂ (fun u v => (sepWalls (N.family hp) u v).ncard) ?_ ?_)
    · exact (one_smul (deckTransformations p) o.1).symm
    · exact congrArg (fun z : deckTransformations p => z • o.1) (one_mul _).symm

/-- **Conjugators.**  Over a necklace of five circles or more an element which conjugates `c` to
an element of length `M`, as `c` is, is linearly short up to a power of `c`. -/
theorem exists_conjugator_of_necklace (N : Necklace F n) (hn : 5 ≤ n) (hp : IsCoveringMap p)
    (hsurj : Surjective p) (ψ : deckTransformations p ≃* SurfaceGroup G) :
    ∃ K, ∀ (c z : SurfaceGroup G) M, c ≠ 1 → HasLengthLE c M → HasLengthLE (z * c * z⁻¹) M →
      ∃ k : ℤ, HasLengthLE (z * c ^ k) (K * M + K) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨o, K, hK⟩ := exists_length_walls N hp hsurj ψ
  refine ⟨K * n * (9 * K) + K * n * 5, fun c z M hc hcM hdM => ?_⟩
  set g := ψ.symm c with hg
  set t := ψ.symm z with ht
  have hg1 : g ≠ 1 := fun e => hc (by rw [← ψ.apply_symm_apply c, ← hg, e, map_one])
  have hh := isHyperbolic_walls N hp hn
  have hle : ∀ i (u v : Place N p),
      (WallSpace.sepIn (placeSide N hp) (fun D => D.1.1) i u v).ncard ≤
      (sepWalls (N.family hp) u.1 v.1).ncard := fun i u v =>
    ncard_le_ncard (fun D hD => hD.2) (finite_sepWalls _ _)
  have hx : ∀ i, (WallSpace.sepIn (placeSide N hp) (fun D => D.1.1) i o (g • o)).ncard ≤ K * M :=
    fun i => (hle i _ _).trans ((hK g).2 M (by rwa [hg, ψ.apply_symm_apply]))
  have hy : ∀ i, (WallSpace.sepIn (placeSide N hp) (fun D => D.1.1) i (t⁻¹ • o)
      (g • t⁻¹ • o)).ncard ≤ K * M := fun i => by
    rw [← WallSpace.ncard_sepIn_smul hh t, smul_inv_smul, smul_smul, smul_smul]
    exact (hle i _ _).trans ((hK _).2 M
      (by rwa [map_mul, map_mul, map_inv, ht, hg, ψ.apply_symm_apply, ψ.apply_symm_apply]))
  obtain ⟨k, hk⟩ := WallSpace.exists_zpow_smul_near hh (c := g)
    (fun U U' hs hU hU' => wall_eq_of_smul_eq hn hg1 hs hU hU') hx hy
  refine ⟨-k, ?_⟩
  have hsum : (sepWalls (N.family hp) o.1 ((g ^ k * t⁻¹) • o.1)).ncard ≤ n * (9 * (K * M) + 5) := by
    rw [mul_smul]
    have hsub : sepWalls (N.family hp) o.1 (g ^ k • t⁻¹ • o.1) ⊆
        ⋃ i ∈ (Finset.univ : Finset (ZMod n)),
          WallSpace.sepIn (placeSide N hp) (fun D => D.1.1) i o (g ^ k • t⁻¹ • o) := fun D hD =>
      mem_iUnion₂.2 ⟨D.1.1, Finset.mem_univ _, rfl, hD⟩
    calc _ ≤ _ := ncard_le_ncard hsub
          (Finset.finite_toSet Finset.univ |>.biUnion fun i _ => hh.finite i _ _)
      _ ≤ ∑ i : ZMod n, (WallSpace.sepIn (placeSide N hp) (fun D => D.1.1) i o
            (g ^ k • t⁻¹ • o)).ncard := Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _i : ZMod n, (9 * (K * M) + 5) := Finset.sum_le_sum fun i _ => hk i
      _ = n * (9 * (K * M) + 5) := by simp
  have hlen := ((hK (g ^ k * t⁻¹)).1.mono (Nat.mul_le_mul_left K hsum)).inv
  rw [map_mul, map_inv, map_zpow, hg, ht, ψ.apply_symm_apply, ψ.apply_symm_apply, mul_inv_rev,
    inv_inv, ← zpow_neg] at hlen
  refine hlen.mono ?_
  have h1 : K * n * (9 * K) * M ≤ (K * n * (9 * K) + K * n * 5) * M :=
    Nat.mul_le_mul_right M (Nat.le_add_right _ _)
  have h2 : K * (n * (9 * (K * M) + 5)) = K * n * (9 * K) * M + K * n * 5 := by ring
  omega

/-- **The genus 2 necklace** in the universal covering, with a marking. -/
theorem exists_genusTwo_necklace :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : SimplyConnectedSpace E)
      (_ : LocallyPathConnectedSpace E) (p : E → HandlebodyProfile.Surface 2),
      IsCoveringMap p ∧ Surjective p ∧ Nonempty (Necklace (HandlebodyProfile.Surface 2) 6) ∧
        Nonempty (deckTransformations p ≃* SurfaceGroup 2) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (HandlebodyProfile.Surface 2)
  have hS := StandardSurface.isSurfaceOfType 2
  have := hS.connectedSpace
  have : PathConnectedSpace (HandlebodyProfile.Surface 2) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, hE, p, hp, hsurj, hsc, hlpc⟩ :=
    exists_simplyConnected_covering (X := HandlebodyProfile.Surface 2)
      (exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := HandlebodyProfile.Surface 2))
  obtain ⟨x⟩ : Nonempty E := inferInstance
  obtain ⟨e⟩ := QuantumRep.nonempty_mulEquiv_surfaceGroup (S := StandardCollar.surface 2) hS (p x)
  let f := (isQuotientCoveringMap_deckTransformations hp hsurj).fundamentalGroupEquiv
    (e := ⟨x, rfl⟩)
  exact ⟨E, hE, hsc, hlpc, p, hp, hsurj, StandardSurface.exists_necklace one_le_two,
    ⟨((MulEquiv.inv' _).trans f.symm).trans e⟩⟩

/-- **Conjugators in genus 2.** -/
theorem exists_genusTwo_conjugator :
    ∃ K, ∀ (c z : SurfaceGroup 2) M, c ≠ 1 → HasLengthLE c M → HasLengthLE (z * c * z⁻¹) M →
      ∃ k : ℤ, HasLengthLE (z * c ^ k) (K * M + K) := by
  obtain ⟨E, _, _, _, p, hp, hsurj, ⟨N⟩, ⟨ψ⟩⟩ := exists_genusTwo_necklace
  exact exists_conjugator_of_necklace N (by omega) hp hsurj ψ

end NormalSurfaces.Conjugacy

end

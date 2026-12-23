import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Basic

/-!
# Powers of the circle

The manifold `circlePower n` is `n` circles. Every closed oriented one-manifold is one of them,
as a manifold and, by the cylinder of such a diffeomorphism, as an object of the bordism category.

## Main definitions

* `circlePowerIncl n i`: the `i`-th circle.
* `circlePowerMap n j`: the map which is `j i` on the `i`-th circle.

## Main results

* `exists_circlePower_diffeomorph`: a closed oriented one-manifold is a power of the circle.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

/-- The `i`-th circle of `circlePower n`. -/
def circlePowerIncl : ∀ n : ℕ, Fin n → Circle → (circlePower n).manifold.carrier
  | 0, i => i.elim0
  | n + 1, i => Fin.lastCases (motive := fun _ => Circle → (circlePower (n + 1)).manifold.carrier)
      Sum.inr (fun i z => Sum.inl (circlePowerIncl n i z)) i

/-- The map out of `circlePower n` which is `j i` on the `i`-th circle. -/
def circlePowerMap {M : Type*} :
    ∀ n : ℕ, (Fin n → Circle → M) → (circlePower n).manifold.carrier → M
  | 0, _ => fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x
  | n + 1, j => Sum.elim (circlePowerMap n (j ∘ Fin.castSucc)) (j (Fin.last n))

@[simp]
theorem circlePowerIncl_last (n : ℕ) :
    circlePowerIncl (n + 1) (Fin.last n) = Sum.inr := by
  simp [circlePowerIncl]

@[simp]
theorem circlePowerIncl_castSucc (n : ℕ) (i : Fin n) :
    circlePowerIncl (n + 1) i.castSucc = fun z => Sum.inl (circlePowerIncl n i z) := by
  simp [circlePowerIncl]

theorem circlePowerMap_incl {M : Type*} {n : ℕ} (j : Fin n → Circle → M) (i : Fin n) (z : Circle) :
    circlePowerMap n j (circlePowerIncl n i z) = j i z := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => simp [circlePowerMap]
    | cast i => simp [circlePowerMap, ih]

/-- Every point of a power of the circle lies on one of the circles. -/
theorem exists_circlePowerIncl {n : ℕ} (x : (circlePower n).manifold.carrier) :
    ∃ i z, circlePowerIncl n i z = x := by
  induction n with
  | zero => exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x
  | succ n ih =>
    rcases x with x | z
    · obtain ⟨i, z, rfl⟩ := ih x
      exact ⟨i.castSucc, z, by simp⟩
    · exact ⟨Fin.last n, z, by simp⟩

theorem circlePowerIncl_injective (n : ℕ) :
    Injective (fun p : Fin n × Circle => circlePowerIncl n p.1 p.2) := by
  induction n with
  | zero => exact fun p => p.1.elim0
  | succ n ih =>
    rintro ⟨i, z⟩ ⟨i', z'⟩ h
    induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;> simp at h
    · exact Prod.ext rfl h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (ih (a₁ := (_, z)) (a₂ := (_, z')) h)
      rfl

/-- Each circle of a power of the circle is included by a local diffeomorphism. -/
theorem isLocalDiffeomorph_circlePowerIncl (n : ℕ) (i : Fin n) :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (circlePowerIncl n i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rw [circlePowerIncl_last]; exact isLocalDiffeomorph_inr
    | cast i =>
      rw [circlePowerIncl_castSucc]
      exact isLocalDiffeomorph_inl.comp (ih i)

/-- Each circle of a power of the circle is included with its orientation. -/
theorem isOrientationPreserving_circlePowerIncl (n : ℕ) (i : Fin n) :
    IsOrientationPreserving circleOrientation (circlePower n).manifold.orientation
      (circlePowerIncl n i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [circlePowerIncl_last]
      exact ManifoldOrientation.isOrientationPreserving_inr _ _
    | cast i =>
      rw [circlePowerIncl_castSucc]
      exact (ManifoldOrientation.isOrientationPreserving_inl _ _).comp (ih i)
        (ContMDiff.inl.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0))
        ((isLocalDiffeomorph_circlePowerIncl n i).mdifferentiable (by simp))

theorem circlePowerMap_injective {M : Type*} {n : ℕ} {j : Fin n → Circle → M}
    (hinj : Injective fun p : Fin n × Circle => j p.1 p.2) : Injective (circlePowerMap n j) := by
  intro x y h
  obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
  obtain ⟨i', z', rfl⟩ := exists_circlePowerIncl y
  rw [circlePowerMap_incl, circlePowerMap_incl] at h
  exact congrArg (fun p : Fin n × Circle => circlePowerIncl n p.1 p.2)
    (hinj (a₁ := (i, z)) (a₂ := (i', z')) h)

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem isLocalDiffeomorph_circlePowerMap {n : ℕ} {j : Fin n → Circle → M}
    (h : ∀ i, IsLocalDiffeomorph (𝓡 1) I ∞ (j i)) :
    IsLocalDiffeomorph (𝓡 1) I ∞ (circlePowerMap n j) := by
  intro x
  obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
  refine (isLocalDiffeomorph_circlePowerIncl n i z).of_comp_right ?_
  rw [show circlePowerMap n j ∘ circlePowerIncl n i = j i from
    funext (circlePowerMap_incl j i)]
  exact h i z

end Smooth

theorem isOrientationPreserving_circlePowerMap {X : ClosedOrientedManifold 1} {n : ℕ}
    {j : Fin n → Circle → X.carrier} (h : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (j i))
    (hor : ∀ i, IsOrientationPreserving circleOrientation X.orientation (j i)) :
    IsOrientationPreserving (circlePower n).manifold.orientation X.orientation
      (circlePowerMap n j) := fun x => by
  obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
  refine PreservesOrientationAt.of_comp_right
    (isOrientationPreserving_circlePowerIncl n i z) ?_
    ((isLocalDiffeomorph_circlePowerMap h).mdifferentiable (by simp) _)
    ((isLocalDiffeomorph_circlePowerIncl n i).mdifferentiable (by simp) z)
  rw [show circlePowerMap n j ∘ circlePowerIncl n i = j i from
    funext (circlePowerMap_incl j i)]
  exact hor i z

/-- A closed oriented one-manifold is a power of the circle. -/
theorem exists_circlePower_diffeomorph (X : ClosedOrientedManifold 1) :
    ∃ (n : ℕ) (φ : (circlePower n).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X.carrier),
      IsOrientationPreserving (circlePower n).manifold.orientation X.orientation φ := by
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) X.carrier
  have hfin : Finite (ConnectedComponents X.carrier) := inferInstance
  let e := (Finite.equivFin (ConnectedComponents X.carrier)).symm
  let U : ConnectedComponents X.carrier → TopologicalSpace.Opens X.carrier := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
  have hU : ∀ c, IsClosed (U c : Set X.carrier) := fun c =>
    (isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe
  have hjc : ∀ c, ∃ j : Circle → X.carrier, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j ∧ Injective j ∧
      IsOrientationPreserving circleOrientation X.orientation j ∧
      range j = ConnectedComponents.mk ⁻¹' {c} := by
    intro c
    have : CompactSpace (U c) := isCompact_iff_compactSpace.1 (hU c).isCompact
    let C : ClosedOrientedManifold 1 :=
      { carrier := U c, orientation := X.orientation.restrict (U c) }
    have : ConnectedSpace C.carrier := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      refine Subtype.connectedSpace (s := (U _ : Set X.carrier)) ?_
      show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    obtain ⟨φ, hφ⟩ := exists_circle_diffeomorph C
    refine ⟨Subtype.val ∘ φ, fun z => (φ.isLocalDiffeomorph z).comp _ _
        ((U c).isLocalDiffeomorph_val _), Subtype.val_injective.comp φ.injective,
      (ManifoldOrientation.isOrientationPreserving_restrict _ _).comp hφ
        (((U c).isLocalDiffeomorph_val (n := ∞)).mdifferentiable (by simp))
        (φ.mdifferentiable (by simp)), ?_⟩
    rw [range_comp, Set.range_eq_univ.2 (show Surjective φ from φ.surjective), image_univ]
    exact Subtype.range_coe
  choose j hj hinj hor hrange using hjc
  set n := Nat.card (ConnectedComponents X.carrier)
  have hcomp : ∀ i z, ConnectedComponents.mk (j (e i) z) = e i := fun i z => by
    have : j (e i) z ∈ range (j (e i)) := mem_range_self z
    rwa [hrange] at this
  have hbij : Bijective (circlePowerMap n fun i => j (e i)) := by
    refine ⟨circlePowerMap_injective fun p q hpq => ?_, fun x => ?_⟩
    · obtain ⟨i, z⟩ := p
      obtain ⟨i', z'⟩ := q
      obtain rfl : i = i' := e.injective <| by
        rw [← hcomp i z, ← hcomp i' z']
        exact congrArg _ hpq
      exact Prod.ext rfl (hinj _ hpq)
    · obtain ⟨z, hz⟩ : x ∈ range (j (e (e.symm (ConnectedComponents.mk x)))) := by
        rw [hrange, e.apply_symm_apply]
        rfl
      exact ⟨circlePowerIncl n _ z, (circlePowerMap_incl _ _ z).trans hz⟩
  refine ⟨n, (isLocalDiffeomorph_circlePowerMap fun i => hj (e i)).diffeomorphOfBijective hbij,
    fun x => ?_⟩
  exact isOrientationPreserving_circlePowerMap (fun i => hj (e i)) (fun i => hor (e i)) x

/-- Every object of the category of two-dimensional bordisms is isomorphic to a tensor power of
the circle, by the cylinder of a diffeomorphism. -/
theorem exists_circlePower_iso (X : Bord 1) :
    ∃ (n : ℕ) (φ : (circlePower n).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X.manifold.carrier)
      (hφ : IsOrientationPreserving (circlePower n).manifold.orientation X.manifold.orientation φ),
      CategoryTheory.IsIso (Bord.ofDiffeomorph φ hφ) := by
  obtain ⟨n, φ, hφ⟩ := exists_circlePower_diffeomorph X.manifold
  exact ⟨n, φ, hφ, (Bord.isoOfDiffeomorph φ hφ).isIso_hom⟩

end Canon.TQFT

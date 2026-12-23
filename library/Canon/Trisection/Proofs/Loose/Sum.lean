/-
Loose systems side by side.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.Naturality
import Canon.Trisection.Proofs.Loose.Value

/-!
# Loose systems side by side

A map that is an orientation preserving local diffeomorphism, injective on a set containing the
curves, keeps the value; and two systems without common points have the product of their values.

## Main results

* `HandleCalculus.exists_curve_map`: the image of a curve.
* `HandleCalculus.HasLooseValue.of_map`, `HandleCalculus.HasLooseValue.union`.
-/

open Set Function Module Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

universe u

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G]

/-- The image of a curve under a local diffeomorphism injective on a set that contains it. -/
theorem exists_curve_map {f : F → G} {U : Set F}
    (hd : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f U) (hi : InjOn f U)
    (γ : SimpleClosedCurve (𝓡 2) F) (hγ : γ.range ⊆ U) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) G, ∀ t, γ' t = f (γ t) := by
  have hf : ∀ t, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (γ t) := fun t =>
    hd ⟨γ t, hγ (mem_range_self t)⟩
  refine ⟨{ toFun := fun t => f (γ t)
            contMDiff_toFun := fun t => (hf t).contMDiffAt.comp t (γ.contMDiff_toFun t)
            periodic := γ.periodic.comp f
            injective_mod := fun s t h => γ.injective_mod s t
              (hi (hγ (mem_range_self s)) (hγ (mem_range_self t)) h)
            immersion := fun t h => ?_ }, fun _ => rfl⟩
  have hc := mfderiv_comp t ((hf t).mdifferentiableAt (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (x := t) (by simp))
  rw [show (fun u => f (γ u)) = f ∘ γ.toFun from rfl, hc] at h
  exact γ.immersion t (((hf t).mfderivToContinuousLinearEquiv (by simp)).injective
    (h.trans (map_zero _).symm))

variable [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ G]
  {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C} {o : ManifoldOrientation (𝓡 2) F}
  {o' : ManifoldOrientation (𝓡 2) G} {I J : Type*} [Finite I] [Finite J]
  {col : I → Fin 3} {col' : J → Fin 3} {z w : k}

/-- An orientation preserving local diffeomorphism injective on the curves keeps the value. -/
theorem HasLooseValue.of_map {γ : I → SimpleClosedCurve (𝓡 2) F}
    {γ' : I → SimpleClosedCurve (𝓡 2) G} {f : F → G} {U : Set F} (hU : ∀ i, (γ i).range ⊆ U)
    (hd : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f U) (hi : InjOn f U)
    (ho : ∀ x ∈ U, PreservesOrientation (differential (𝓡 2) (𝓡 2) f x).toLinearMap (o.orient x)
      (o'.orient (f x)))
    (hγ : ∀ i t, γ' i t = f (γ i t)) (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) :
    HasLooseValue P Q R ΛA ΛB ΛC o' col γ' z := by
  obtain ⟨X, hX, M, pt, hM, rfl⟩ := h
  have hr : ∀ i, (γ' i).range = f '' (γ i).range := fun i => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg Set.range (funext (hγ i))
  have hptU : ∀ x, pt x ∈ U := fun x => by
    obtain ⟨ne1, -, -⟩ := add_one_ne (M.miss x)
    rw [← hM.apply_time ne1]
    exact hU _ (mem_range_self _)
  refine ⟨X, hX, M, f ∘ pt, ⟨fun x y e => hM.injective (hi (hptU x) (hptU y) e),
    fun x i hx => by rw [hγ, hM.apply_pos x i hx]; rfl, fun x i hx => ?_,
    fun i j a hc hi' hj => ?_, hM.windowed, fun x => ?_⟩, rfl⟩
  · obtain ⟨p, hp, e⟩ := (hr i).subset hx
    exact hM.on_of_mem x i (hi (hU i hp) (hptU x) e ▸ hp)
  · obtain ⟨p, hp, rfl⟩ := (hr i).subset hi'
    obtain ⟨q, hq, e⟩ := (hr j).subset hj
    obtain ⟨x, hx⟩ := hM.exists_crossing i j p hc hp (hi (hU j hq) (hU i hp) e ▸ hq)
    exact ⟨x, congrArg f hx⟩
  · obtain ⟨ne1, ne2, -⟩ := add_one_ne (M.miss x)
    have hv : ∀ i t, (γ' i).velocity t =
        differential (𝓡 2) (𝓡 2) f (γ i t) ((γ i).velocity t) := fun i t =>
      velocity_of_map (hγ i)
        ((hd ⟨γ i t, hU i (mem_range_self t)⟩).mdifferentiableAt (by simp))
    rw [hM.sign_iff, IsPositivePair, IsPositivePair, hv, hv, hM.apply_time ne1, hM.apply_time ne2]
    obtain ⟨e, he⟩ := ho (pt x) (hptU x)
    rw [he]
    refine iff_of_eq (congrArg _ (funext fun r => ?_))
    simp only [frameMap, comp_apply]
    rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast e r) =
      Fin.cast finrank_euclideanSpace_fin r from Fin.ext rfl]
    generalize Fin.cast finrank_euclideanSpace_fin r = u
    fin_cases u <;> rfl

/-- Two systems without common points have the product of their values. -/
theorem HasLooseValue.union {γ : I → SimpleClosedCurve (𝓡 2) G}
    {δ : J → SimpleClosedCurve (𝓡 2) G} (hd : ∀ i j, Disjoint (γ i).range (δ j).range)
    (h : HasLooseValue P Q R ΛA ΛB ΛC o' col γ z)
    (h' : HasLooseValue P Q R ΛA ΛB ΛC o' col' δ w) :
    HasLooseValue P Q R ΛA ΛB ΛC o' (Sum.elim col col') (Sum.elim γ δ) (z * w) := by
  obtain ⟨X, hX, M, pt, hM, rfl⟩ := h
  obtain ⟨Y, hY, N, pt', hN, rfl⟩ := h'
  have hptM : ∀ x, ∃ i, pt x ∈ (γ i).range := fun x =>
    ⟨_, _, hM.apply_time (add_one_ne (M.miss x)).1⟩
  have hptN : ∀ y, ∃ j, pt' y ∈ (δ j).range := fun y =>
    ⟨_, _, hN.apply_time (add_one_ne (N.miss y)).1⟩
  refine ⟨X ⊕ Y, inferInstance, M.sum N, Sum.elim pt pt', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    Marking.value_sum P Q R ΛA ΛB ΛC⟩
  · refine hM.injective.sumElim hN.injective fun x y e => ?_
    obtain ⟨i, hi⟩ := hptM x
    obtain ⟨j, hj⟩ := hptN y
    exact disjoint_left.1 (hd i j) hi (e ▸ hj)
  · rintro (x | y) (i | j) hx
    · exact hM.apply_pos x i (by simpa [Marking.on_sum_inl] using hx)
    · simp [Marking.on_sum_inr] at hx
    · simp [Marking.on_sum_inl] at hx
    · exact hN.apply_pos y j (by simpa [Marking.on_sum_inr] using hx)
  · rintro (x | y) (i | j) hx
    · simpa [Marking.on_sum_inl] using hM.on_of_mem x i hx
    · obtain ⟨i, hi⟩ := hptM x
      exact absurd hx (disjoint_left.1 (hd i j) hi)
    · obtain ⟨j, hj⟩ := hptN y
      exact absurd hj (disjoint_left.1 (hd i j) hx)
    · simpa [Marking.on_sum_inr] using hN.on_of_mem y j hx
  · rintro (i | i) (j | j) p hc hp hq
    · obtain ⟨x, hx⟩ := hM.exists_crossing i j p hc hp hq
      exact ⟨.inl x, hx⟩
    · exact absurd hq (disjoint_left.1 (hd i j) hp)
    · exact absurd hp (disjoint_left.1 (hd j i) hq)
    · obtain ⟨y, hy⟩ := hN.exists_crossing i j p hc hp hq
      exact ⟨.inr y, hy⟩
  · rintro (i | j) x y hx hy
    · obtain ⟨x, rfl, hx'⟩ := Marking.on_sum_inl.1 hx
      obtain ⟨y, rfl, hy'⟩ := Marking.on_sum_inl.1 hy
      exact hM.windowed i x y hx' hy'
    · obtain ⟨x, rfl, hx'⟩ := Marking.on_sum_inr.1 hx
      obtain ⟨y, rfl, hy'⟩ := Marking.on_sum_inr.1 hy
      exact hN.windowed j x y hx' hy'
  · rintro (x | y)
    exacts [hM.sign_iff x, hN.sign_iff y]

end HandleCalculus

end

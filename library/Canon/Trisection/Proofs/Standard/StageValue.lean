/-
Values of loose systems along stages of stabilisation.
-/
import Canon.Trisection.Proofs.Loose.Pair
import Canon.Trisection.Proofs.Standard.Chain

/-!
# Values along stages

The two systems and the further curves of a stage are a system of curves of three colours.  A map
which is injective and keeps the orientation near the curves carries a loose system and its value
along, so along a lift the value is multiplied by the pairing of the two cotraces: the new pair
meets once and is away from the other curves.

## Main definitions and results

* `HandleCalculus.IsLooseSystem.map`, `HandleCalculus.HasLooseValue.map`.
* `HandleCalculus.Standard.Stage.HasValue`, `HandleCalculus.Standard.Stage.HasValue.lift`.
-/

open Set Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Canon Canon.CodeValue

variable {I : Type*} {F G : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G]
  {col : I → Fin 3} {γ : I → SimpleClosedCurve (𝓡 2) F} {γ' : I → SimpleClosedCurve (𝓡 2) G}
  {f : F → G} {O : Set F}

/-- A local diffeomorphism injective on a set holding the curves carries a loose system to one. -/
theorem IsLooseSystem.map (hl : IsLooseSystem col γ) (hO : ∀ i, (γ i).range ⊆ O)
    (hi : InjOn f O) (hf : ∀ p ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f p)
    (he : ∀ i t, γ' i t = f (γ i t)) : IsLooseSystem col γ' where
  disjoint i j hc hne := disjoint_left.2 <| by
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    rw [he, he] at ht
    exact disjoint_left.1 (hl.disjoint i j hc hne) (mem_range_self s)
      ⟨t, hi (hO _ (mem_range_self t)) (hO _ (mem_range_self s)) ht⟩
  transverse i j hc s t hst := by
    have hs := hO i (mem_range_self s)
    rw [he, he] at hst
    have hp : γ i s = γ j t := hi hs (hO j (mem_range_self t)) hst
    have hl' := hf _ hs
    rw [velocity_of_map (he i) (hl'.mdifferentiableAt (by simp)),
      velocity_of_map (he j) ((hf _ (hO j (mem_range_self t))).mdifferentiableAt (by simp)), ← hp]
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      differential (𝓡 2) (𝓡 2) f (γ i s)
    show Submodule.span ℝ {L ((γ i).velocity s), L ((γ j).velocity t)} = ⊤
    rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image,
      hl.transverse i j hc s t hp, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (bijective_differential hl' (by simp)).2
  noTriple i j l h₁ h₂ h₃ z := by
    rintro ⟨a, rfl⟩ ⟨b, hb⟩ ⟨c, hc⟩
    rw [he, he] at hb hc
    refine hl.noTriple i j l h₁ h₂ h₃ _ (mem_range_self a) ?_ ?_
    · exact ⟨b, hi (hO j (mem_range_self b)) (hO i (mem_range_self a)) hb⟩
    · exact ⟨c, hi (hO l (mem_range_self c)) (hO i (mem_range_self a)) hc⟩

variable [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ G] {o : ManifoldOrientation (𝓡 2) F}
  {o' : ManifoldOrientation (𝓡 2) G} {X : Type} {M : Marking col X} {pt : X → F}

/-- A local diffeomorphism injective on a set holding the curves and keeping the orientation
there carries a marking to one of the images. -/
theorem IsMarkingOf.map (h : IsMarkingOf o γ M pt) (hO : ∀ i, (γ i).range ⊆ O) (hi : InjOn f O)
    (hf : ∀ p ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f p)
    (ho : ∀ p ∈ O, PreservesOrientationAt o o' f p) (he : ∀ i t, γ' i t = f (γ i t)) :
    IsMarkingOf o' γ' M (f ∘ pt) := by
  have hpt : ∀ x, pt x ∈ O := fun x => by
    obtain ⟨ne1, -, -⟩ := add_one_ne (M.miss x)
    exact hO _ (h.on_iff.1 (Marking.on_curve ne1))
  have hr : ∀ i p, p ∈ O → f p ∈ (γ' i).range → p ∈ (γ i).range := by
    rintro i p hp ⟨t, ht⟩
    rw [he] at ht
    exact ⟨t, hi (hO i (mem_range_self t)) hp ht⟩
  refine ⟨fun x y e => h.injective (hi (hpt x) (hpt y) e),
    fun x i hx => (he i _).trans (congrArg f (h.apply_pos x i hx)),
    fun x i hx => h.on_of_mem x i (hr i _ (hpt x) hx), fun i j z hc hzi hzj => ?_, h.windowed,
    fun x => ?_⟩
  · obtain ⟨t, rfl⟩ := hzi
    rw [he] at hzj ⊢
    obtain ⟨x, hx⟩ := h.exists_crossing i j (γ i t) hc (mem_range_self t)
      (hr j _ (hO i (mem_range_self t)) hzj)
    exact ⟨x, congrArg f hx⟩
  · obtain ⟨ne1, ne2, -⟩ := add_one_ne (M.miss x)
    have hv : ∀ i t, (γ' i).velocity t =
        differential (𝓡 2) (𝓡 2) f (γ i t) ((γ i).velocity t) := fun i t =>
      velocity_of_map (he i) ((hf _ (hO i (mem_range_self t))).mdifferentiableAt (by simp))
    rw [h.sign_iff, IsPositivePair, IsPositivePair, hv, hv, h.apply_time ne1, h.apply_time ne2]
    obtain ⟨e, he'⟩ := ho (pt x) (hpt x)
    rw [comp_apply, he']
    refine iff_of_eq (congrArg _ (funext fun r => ?_))
    simp only [frameMap, comp_apply]
    rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast e r) =
      Fin.cast finrank_euclideanSpace_fin r from Fin.ext rfl]
    generalize Fin.cast finrank_euclideanSpace_fin r = u
    fin_cases u <;> rfl

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
  {R : C →ₗ[k] A →ₗ[k] k} {ΛA : A} {ΛB : B} {ΛC : C} {z : k}

/-- A map injective and positive near the curves keeps the value. -/
theorem HasLooseValue.map [Finite I] (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z)
    (hO : ∀ i, (γ i).range ⊆ O) (hi : InjOn f O)
    (hf : ∀ p ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f p)
    (ho : ∀ p ∈ O, PreservesOrientationAt o o' f p) (he : ∀ i t, γ' i t = f (γ i t)) :
    HasLooseValue P Q R ΛA ΛB ΛC o' col γ' z := by
  obtain ⟨X, hX, M, pt, hM, rfl⟩ := h
  exact ⟨X, hX, M, _, hM.map hO hi hf ho he, rfl⟩

namespace Standard

variable {N : ClosedOrientedManifold 3} {m g : ℕ}

/-- The colours of the curves of a stage: `0` for the system outside the side, `1` for the system
of the side and `2` for the further curves. -/
def stageCol (g m : ℕ) : Fin g ⊕ Fin g ⊕ Fin m → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

namespace Stage

/-- All curves of a stage. -/
def allCurves (σ : Stage N m g) :
    Fin g ⊕ Fin g ⊕ Fin m → SimpleClosedCurve (𝓡 2) σ.surface.carrier :=
  Sum.elim σ.right.curve (Sum.elim σ.left.curve σ.curve)

/-- The curves of a stage are loose, of value `z`. -/
def HasValue (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) (σ : Stage N m g) (z : k) : Prop :=
  IsLooseSystem (stageCol g m) σ.allCurves ∧
    HasLooseValue P Q R ΛA ΛB ΛC σ.surface.orientation (stageCol g m) σ.allCurves z

/-- A lift multiplies the value by the pairing of the cotraces. -/
theorem HasValue.lift (hb : IsBracketInput P Q R ΛA ΛB ΛC) {σ : Stage N m g}
    {τ : Stage N m (g + 1)} (hl : σ.LiftsTo τ) (h : σ.HasValue P Q R ΛA ΛB ΛC z) :
    τ.HasValue P Q R ΛA ΛB ΛC (P ΛA ΛB * z) := by
  obtain ⟨f, O, hlift, hf⟩ := hl
  set γ : Fin g ⊕ Fin g ⊕ Fin m → SimpleClosedCurve (𝓡 2) τ.surface.carrier :=
    Sum.elim (fun i => τ.right.curve i.succ) (Sum.elim (fun i => τ.left.curve i.succ) τ.curve)
  have hO : ∀ i, (σ.allCurves i).range ⊆ O := by
    rintro (i | i | i)
    exacts [hlift.right_subset i, hlift.left_subset i, (hf i).1]
  have he : ∀ i t, γ i t = f (σ.allCurves i t) := by
    rintro (i | i | i) t
    exacts [hlift.right_succ i t, hlift.left_succ i t, (hf i).2 t]
  have hsub : ∀ i, (γ i).range ⊆ f '' O := by
    rintro i _ ⟨t, rfl⟩
    exact ⟨_, hO i (mem_range_self t), (he i t).symm⟩
  have ha : ∀ i, Disjoint (τ.right.curve 0).range (γ i).range := fun i =>
    hlift.right_disjoint.mono_right (hsub i)
  have hb' : ∀ i, Disjoint (τ.left.curve 0).range (γ i).range := fun i =>
    hlift.left_disjoint.mono_right (hsub i)
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hlift.meetsOnce.2
  have hl₁ := h.1.map hO hlift.injOn hlift.isLocalDiffeomorphAt he
  have hv₁ := h.2.map hO hlift.injOn hlift.isLocalDiffeomorphAt hlift.preservesOrientationAt he
  have hl₂ := hl₁.addPair hlift.meetsOnce.symm.1 hlift.meetsOnce.1 ha hb'
  have hv₂ := hv₁.addPair hb ha hb' (p := p) (by rw [inter_comm]; exact hp)
  let e : Option (Option (Fin g ⊕ Fin g ⊕ Fin m)) ≃ Fin (g + 1) ⊕ Fin (g + 1) ⊕ Fin m :=
    { toFun := fun i => i.elim (.inl 0) fun j => j.elim (.inr (.inl 0))
        (Sum.elim (fun i => .inl i.succ) (Sum.elim (fun i => .inr (.inl i.succ))
          fun i => .inr (.inr i)))
      invFun := Sum.elim (Fin.cases none fun i => some (some (.inl i)))
        (Sum.elim (Fin.cases (some none) fun i => some (some (.inr (.inl i))))
          fun i => some (some (.inr (.inr i))))
      left_inv := by rintro (_ | _ | (i | i | i)) <;> simp
      right_inv := by
        rintro (i | i | i)
        · cases i using Fin.cases <;> simp
        · cases i using Fin.cases <;> simp
        · simp }
  have hcol : ∀ i, stageCol (g + 1) m (e i) = Marking.pairCol (stageCol g m) i := by
    rintro (_ | _ | (i | i | i)) <;> rfl
  have hcur : ∀ i, τ.allCurves (e i) = pairCurves γ (τ.right.curve 0) (τ.left.curve 0) i := by
    rintro (_ | _ | (i | i | i)) <;> rfl
  refine ⟨⟨fun i j hc hne => ?_, fun i j hc => ?_, fun i j l h₁ h₂ h₃ w => ?_⟩,
    hv₂.comp_equiv e hcol hcur⟩ <;> obtain ⟨i, rfl⟩ := e.surjective i <;>
    obtain ⟨j, rfl⟩ := e.surjective j
  · rw [hcur, hcur]
    rw [hcol, hcol] at hc
    exact hl₂.disjoint i j hc fun h => hne (congrArg e h)
  · rw [hcur, hcur]
    rw [hcol, hcol] at hc
    exact hl₂.transverse i j hc
  · obtain ⟨l, rfl⟩ := e.surjective l
    rw [hcol, hcol] at h₁ h₂ h₃
    rw [hcur, hcur, hcur]
    exact hl₂.noTriple i j l h₁ h₂ h₃ w

end Stage

end Standard

end HandleCalculus

end

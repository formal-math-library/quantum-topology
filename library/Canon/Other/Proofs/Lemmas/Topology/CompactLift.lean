import Mathlib.Topology.Homotopy.Lifting

/-!
# Compact lifts along a deformation

A compact set of a space below a covering which deforms within itself into a part `A` lifts: over
each compact, relatively open set of points over `A` lies the set of points whose lifted tracks end
there, and it is compact and relatively open too.
-/

open Set Topology
open scoped unitInterval

namespace Canon

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {p : X → M}

/-- A preconnected set in `Y` that meets a compact set relatively open in `Y` lies in it. -/
theorem mem_of_isPreconnected_of_isCompact [T2Space X] {T Y C : Set X} (hT : IsCompact T)
    (hTo : ∃ O, IsOpen O ∧ T = O ∩ Y) (hC : IsPreconnected C) (hCY : C ⊆ Y) {z w : X}
    (hz : z ∈ C) (hw : w ∈ C) (hzT : z ∈ T) : w ∈ T := by
  by_contra hwT
  obtain ⟨O, hO, rfl⟩ := hTo
  obtain ⟨v, hv, hvO, hvT⟩ := hC O (O ∩ Y)ᶜ hO hT.isClosed.isOpen_compl
    (fun v _ ↦ (em (v ∈ O ∩ Y)).imp And.left id) ⟨z, hz, hzT.1⟩ ⟨w, hw, hwT⟩
  exact hvT ⟨hvO, hCY hv⟩

/-- Relatively open sets over two closed parts which agree over both form one. -/
theorem exists_isOpen_union_inter {T₁ T₂ Y₁ Y₂ : Set X} (hY₁ : IsClosed Y₁) (hY₂ : IsClosed Y₂)
    (h₁ : ∃ O, IsOpen O ∧ T₁ = O ∩ Y₁) (h₂ : ∃ O, IsOpen O ∧ T₂ = O ∩ Y₂)
    (h : T₁ ∩ Y₂ = T₂ ∩ Y₁) : ∃ O, IsOpen O ∧ T₁ ∪ T₂ = O ∩ (Y₁ ∪ Y₂) := by
  obtain ⟨O₁, hO₁, rfl⟩ := h₁
  obtain ⟨O₂, hO₂, rfl⟩ := h₂
  refine ⟨(O₁ ∪ Y₁ᶜ) ∩ (O₂ ∪ Y₂ᶜ), (hO₁.union hY₁.isOpen_compl).inter (hO₂.union hY₂.isOpen_compl),
    Set.ext fun z ↦ ?_⟩
  have hz := Set.ext_iff.1 h z
  simp only [mem_inter_iff, mem_union, mem_compl_iff] at hz ⊢
  tauto

/-- **Compact lifts.** Let `H` deform a compact set `Y` within itself into `A`, and let `f` embed
`Y` below a covering. The points over `f '' Y` whose lifted tracks end in a compact, relatively
open set over `f '' A` form a compact, relatively open set. -/
theorem exists_compact_lift [T2Space X] [T2Space M] (hp : IsCoveringMap p) {E : Type*}
    [TopologicalSpace E] {Y : Set E} (hY : IsCompact Y) {f : E → M} (hf : ContinuousOn f Y)
    (hinj : InjOn f Y) {H : ℝ × E → E} (hH : ContinuousOn H (Icc 0 1 ×ˢ Y))
    (hH0 : ∀ y ∈ Y, H (0, y) = y) (hHY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, H (t, y) ∈ Y)
    {A : Set E} (hA : ∀ y ∈ Y, H (1, y) ∈ A) {T : Set X} (hT : IsCompact T)
    (hTo : ∃ O, IsOpen O ∧ T = O ∩ p ⁻¹' (f '' A)) :
    ∃ R : Set X, IsCompact R ∧ R ⊆ p ⁻¹' (f '' Y) ∧ (∃ O, IsOpen O ∧ R = O ∩ p ⁻¹' (f '' Y)) ∧
      ∀ z, ∀ y ∈ Y, f y = p z →
        ∃ G : C(I, X), G 0 = z ∧ (∀ t : I, p (G t) = f (H (t, y))) ∧ (z ∈ R ↔ G 1 ∈ T) := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
  let e : Y ≃ₜ f '' Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f Y hinj)
    ((hf.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _)
  let Z := {z : X // p z ∈ f '' Y}
  let y : Z → Y := fun z ↦ e.symm ⟨p z, z.2⟩
  have hy : Continuous y :=
    e.symm.continuous.comp ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
  have hfy : ∀ z : Z, f (y z) = p z := fun z ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨p z, z.2⟩)
  have hF : Continuous fun w : I × Y ↦ f (H (w.1, w.2)) :=
    hf.comp_continuous (hH.comp_continuous (f := fun w : I × Y ↦ ((w.1 : ℝ), (w.2 : E)))
      (by fun_prop) fun w ↦ ⟨w.1.2, w.2.2⟩) fun w ↦ hHY _ w.1.2 _ w.2.2
  let Φ : C(I × Z, M) := ⟨fun w ↦ f (H (w.1, y w.2)),
    hF.comp (continuous_fst.prodMk (hy.comp continuous_snd))⟩
  have hΦ0 : ∀ z : Z, Φ (0, z) = p ((⟨Subtype.val, continuous_subtype_val⟩ : C(Z, X)) z) :=
    fun z ↦ by
      show f (H (((0 : I) : ℝ), y z)) = _
      rw [Icc.coe_zero, hH0 _ (y z).2]
      exact hfy z
  let G := hp.liftHomotopy Φ _ hΦ0
  have hG : ∀ w, p (G w) = Φ w := congrFun (hp.liftHomotopy_lifts Φ _ hΦ0)
  have hG0 : ∀ z : Z, G (0, z) = z := hp.liftHomotopy_zero Φ _ hΦ0
  let A' := {w : Y × T // f (H ((1 : I), w.1)) = p w.2}
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have : CompactSpace A' := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_eq
    (hF.comp (continuous_const.prodMk continuous_fst))
    (hp.continuous.comp (continuous_subtype_val.comp continuous_snd))))
  let Ψ : C(I × A', M) := ⟨fun w ↦ f (H (σ w.1, w.2.1.1)),
    hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (continuous_fst.comp ((continuous_subtype_val : Continuous (Subtype.val : A' → _)).comp
        continuous_snd)))⟩
  have hΨ0 : ∀ a : A', Ψ (0, a) =
      p ((⟨fun a : A' ↦ (a.1.2 : X), by fun_prop⟩ : C(A', X)) a) := fun a ↦ by
    show f (H (((σ 0 : I) : ℝ), a.1.1)) = _
    rw [unitInterval.symm_zero]
    exact a.2
  let G' := hp.liftHomotopy Ψ _ hΨ0
  have hG' : ∀ w, p (G' w) = Ψ w := congrFun (hp.liftHomotopy_lifts Ψ _ hΨ0)
  have hG'0 : ∀ a : A', G' (0, a) = a.1.2 := hp.liftHomotopy_zero Ψ _ hΨ0
  set R : Set X := range fun a : A' ↦ G' (1, a)
  have hRY : R ⊆ p ⁻¹' (f '' Y) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a.1.1, a.1.1.2, ?_⟩
    rw [hG']
    show _ = f (H (((σ 1 : I) : ℝ), a.1.1))
    rw [unitInterval.symm_one, Icc.coe_zero, hH0 _ a.1.1.2]
  have key : ∀ z : Z, (z : X) ∈ R ↔ G (1, z) ∈ T := by
    intro z
    constructor
    · rintro ⟨a, ha⟩
      have ha' : G' (1, a) = (z : X) := ha
      have hya : (y z : E) = a.1.1 := by
        refine hinj (y z).2 a.1.1.2 ?_
        rw [hfy, ← ha', hG']
        show f (H (((σ 1 : I) : ℝ), a.1.1)) = _
        rw [unitInterval.symm_one, Icc.coe_zero, hH0 _ a.1.1.2]
      have := hp.eq_of_comp_eq (g₁ := fun t : I ↦ G (t, z)) (g₂ := fun t : I ↦ G' (σ t, a))
        (by fun_prop) (by fun_prop) (funext fun t ↦ by
          show p (G (t, z)) = p (G' (σ t, a))
          rw [hG, hG']
          show f (H (t, y z)) = f (H (σ (σ t), a.1.1))
          rw [unitInterval.symm_symm, hya])
        0 (by simp [hG0, ha'])
      have h1 := congrFun this 1
      simp only [unitInterval.symm_one, hG'0] at h1
      exact h1 ▸ a.1.2.2
    · intro hzT
      let a : A' := ⟨(y z, ⟨_, hzT⟩), (hG (1, z)).symm⟩
      refine ⟨a, ?_⟩
      have := hp.eq_of_comp_eq (g₁ := fun t : I ↦ G' (t, a)) (g₂ := fun t : I ↦ G (σ t, z))
        (by fun_prop) (by fun_prop) (funext fun t ↦ by
          show p (G' (t, a)) = p (G (σ t, z))
          rw [hG, hG']
          rfl)
        0 (by simp only [hG'0, unitInterval.symm_zero]; rfl)
      exact (congrFun this 1).trans (by simp only [unitInterval.symm_one, hG0])
  obtain ⟨O, hO, hTO⟩ := hTo
  obtain ⟨O', hO', hO'eq⟩ := isOpen_induced_iff.1
    (hO.preimage (show Continuous fun z : Z ↦ G (1, z) by fun_prop))
  refine ⟨R, isCompact_range (by fun_prop), hRY, ⟨O', hO', Set.ext fun z ↦ ?_⟩,
    fun z w hw hwz ↦ ?_⟩
  · have hmem : ∀ hz : p z ∈ f '' Y, z ∈ O' ↔ z ∈ R := fun hz ↦ by
      have e₁ : z ∈ O' ↔ G (1, ⟨z, hz⟩) ∈ O := (Set.ext_iff.1 hO'eq ⟨z, hz⟩ :)
      rw [e₁, key ⟨z, hz⟩, hTO]
      refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
      rw [mem_preimage, hG]
      exact mem_image_of_mem f (hA _ (y ⟨z, hz⟩).2)
    exact ⟨fun hz ↦ ⟨(hmem (hRY hz)).2 hz, hRY hz⟩, fun hz ↦ (hmem hz.2).1 hz.1⟩
  · let z' : Z := ⟨z, w, hw, hwz⟩
    refine ⟨G.comp ⟨fun t ↦ (t, z'), by fun_prop⟩, hG0 z', fun t ↦ ?_, key z'⟩
    show p (G (t, z')) = _
    rw [hG]
    show f (H (t, y z')) = _
    rw [hinj (y z').2 hw ((hfy z').trans hwz.symm)]

end Canon

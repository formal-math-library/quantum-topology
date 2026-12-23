/-
Piecewise affine homeomorphisms from straightened cell systems.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.CellSystem
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.ConeFill
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Disc
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.EdgeArc

/-!
# The piecewise affine map of a straight cell system

If the arcs of a cell system of a triangulated surface, and their images under a homeomorphism,
run in edges of subdivisions, then the homeomorphism is isotopic to a piecewise affine one: take
a piecewise affine map on each arc, end to end, and fill it over each disc.

## Main results

* `NormalSurfaces.Conjugacy.CellSystem.exists_piecewiseAffine`: the piecewise affine map.
-/

open Set Metric Geometry Homeomorph Canon

namespace NormalSurfaces.Conjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- A disc of the space with rim in the edges of a subdivision is a piecewise affine square. -/
theorem exists_bijOn_plBall_of_space_eq (hM : TopManifold.IsTopologicalManifold 2 K.space)
    {K' : SimplicialComplex ℝ E} (hK' : K'.faces.Finite) (hs : K'.space = K.space)
    {δ : C((closedBall (0 : ℂ) 1), K.space)} (hδ : Function.Injective δ)
    (hrim : ∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → (δ z : E) ∈ edgeUnion K') :
    ∃ j, IsPiecewiseAffineBijOn j (plBall 2) (range fun z => (δ z : E)) ∧
      j '' plSphere 1 = (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1} := by
  have hM' : TopManifold.IsTopologicalManifold 2 K'.space :=
    hM.of_homeomorph (Homeomorph.setCongr hs.symm)
  exact exists_bijOn_plBall_of_disc (δ := ⟨fun z => ⟨δ z, hs.symm ▸ (δ z).2⟩, by fun_prop⟩) hM'
    hK' (fun a b h => hδ (Subtype.ext (congrArg Subtype.val h :)))
    (image_subset_iff.2 fun z hz => hrim z hz)

/-- On the arcs a piecewise affine map carries each arc onto its image, end to end.  On given arcs
where `g` is piecewise affine it is `g`. -/
theorem CellSystem.exists_arcs_map {ι κ : Type*} [Finite κ]
    (C : CellSystem K.space ι κ) (g : K.space ≃ₜ K.space) {K₁ K₂ : SimplicialComplex ℝ E}
    (hK₁ : K₁.faces.Finite) (hK₂ : K₂.faces.Finite) (h₁ : ∀ a s, (C.arc a s : E) ∈ edgeUnion K₁)
    (h₂ : ∀ a s, (g (C.arc a s) : E) ∈ edgeUnion K₂) {P : Set κ} {σ : E → E}
    (hσ : ∀ a ∈ P, IsPiecewiseAffineOn σ (range fun s => (C.arc a s : E)))
    (hσg : ∀ a ∈ P, ∀ s, σ (C.arc a s) = g (C.arc a s)) :
    ∃ φ : E → E, IsPiecewiseAffineOn φ (⋃ a, range fun s => (C.arc a s : E)) ∧
      InjOn φ (⋃ a, range fun s => (C.arc a s : E)) ∧
      (∀ a, φ '' range (fun s => (C.arc a s : E)) = range fun s => (g (C.arc a s) : E)) ∧
      ∀ a s, a ∈ P ∨ s = 0 ∨ s = 1 → φ (C.arc a s) = g (C.arc a s) := by
  classical
  set D := C.map g
  -- the arcs
  let γ : κ → C(unitInterval, E) := fun a => ⟨fun s => C.arc a s, by fun_prop⟩
  let γ' : κ → C(unitInterval, E) := fun a => ⟨fun s => D.arc a s, by fun_prop⟩
  have hex : ∀ a, ∃ φ, IsPiecewiseAffineBijOn φ (range (γ a)) (range (γ' a)) ∧
      ∀ s, a ∈ P ∨ s = 0 ∨ s = 1 → φ (γ a s) = γ' a s := fun a => by
    have hD : Function.Injective (γ' a) := fun s t h => D.injective_arc a (Subtype.ext h)
    by_cases ha : a ∈ P
    · refine ⟨σ, ⟨hσ a ha, ?_, ?_, ?_⟩, fun s _ => hσg a ha s⟩
      · rintro _ ⟨s, rfl⟩
        exact ⟨s, (hσg a ha s).symm⟩
      · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
        rw [hD ((hσg a ha s).symm.trans (h.trans (hσg a ha t)))]
      · rintro _ ⟨s, rfl⟩
        exact ⟨γ a s, mem_range_self s, hσg a ha s⟩
    · obtain ⟨φ, hφ, h0, h1⟩ := exists_bijOn_arc (γ := γ a) hK₁ hK₂
        (fun s t h => C.injective_arc a (Subtype.ext h)) hD
        (range_subset_iff.2 fun s => h₁ a s) (range_subset_iff.2 fun s => h₂ a s)
      exact ⟨φ, hφ, fun s hs => (hs.resolve_left ha).elim (fun h => h ▸ h0) fun h => h ▸ h1⟩
  choose φa hφa hφP using hex
  have hφend : ∀ a s, s = 0 ∨ s = 1 → φa a (γ a s) = γ' a s := fun a s hs => hφP a s (.inr hs)
  set S : Set E := ⋃ a, range (γ a)
  let φ : E → E := fun x => if h : ∃ a, x ∈ range (γ a) then φa h.choose x else x
  have hφ : ∀ a s, φ (γ a s) = φa a (γ a s) := by
    intro a s
    have h : ∃ b, γ a s ∈ range (γ b) := ⟨a, mem_range_self s⟩
    simp only [φ, dif_pos h]
    obtain ⟨t, ht⟩ := h.choose_spec
    generalize h.choose = b at ht ⊢
    rcases eq_or_ne b a with rfl | hba
    · rfl
    · have ht' : C.arc b t = C.arc a s := Subtype.ext ht
      rw [hφend a s (C.eq_zero_or_one a b s t hba.symm ht'.symm), ← ht,
        hφend b t (C.eq_zero_or_one b a t s hba ht')]
      show ((g (C.arc b t) : K.space) : E) = g (C.arc a s)
      rw [ht']
  have hφmem : ∀ a s, ∃ t, γ' a t = φ (γ a s) := fun a s =>
    hφ a s ▸ (hφa a).bijOn.mapsTo (mem_range_self s)
  have hφS : IsPiecewiseAffineOn φ S := by
    refine isPiecewiseAffineOn_of_finite_cover
      (fun a => (isCompact_range (γ a).continuous).isClosed) subset_rfl fun a => ?_
    refine ((hφa a).isPiecewiseAffineOn.mono inter_subset_right).congr fun x hx => ?_
    obtain ⟨s, rfl⟩ := hx.2
    exact hφ a s
  have hφinj : InjOn φ S := by
    intro x hx y hy h
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hy
    rcases eq_or_ne a b with rfl | hab
    · rw [hφ, hφ] at h
      exact (hφa a).bijOn.injOn (mem_range_self s) (mem_range_self t) h
    · obtain ⟨u, hu⟩ := hφmem a s
      obtain ⟨v, hv⟩ := hφmem b t
      have huv : D.arc a u = D.arc b v := Subtype.ext (hu.trans (h.trans hv.symm))
      have hau := D.eq_zero_or_one a b u v hab huv
      have hbv := D.eq_zero_or_one b a v u hab.symm huv.symm
      rw [hφ] at hu hv
      have e1 := (hφa a).bijOn.injOn (mem_range_self u) (mem_range_self s)
        ((hφend a u hau).trans hu)
      have e2 := (hφa b).bijOn.injOn (mem_range_self v) (mem_range_self t)
        ((hφend b v hbv).trans hv)
      rw [← e1, ← e2]
      exact congrArg Subtype.val (g.injective huv)
  refine ⟨φ, hφS, hφinj, fun a => ?_, fun a s hs => (hφ a s).trans (hφP a s hs)⟩
  ext y
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact hφmem a s
  · rintro ⟨t, rfl⟩
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (hφa a).bijOn.surjOn (mem_range_self t)
    exact ⟨γ a s, mem_range_self s, (hφ a s).trans hs⟩

omit [FiniteDimensional ℝ E] in
/-- A map of the arcs onto their images, end to end, carries the rim of each disc onto the rim of
its image. -/
theorem CellSystem.image_inter_arcs {ι κ : Type*} (C : CellSystem K.space ι κ)
    (g : K.space ≃ₜ K.space) {φ : E → E}
    (harc : ∀ a, φ '' range (fun s => (C.arc a s : E)) = range fun s => (g (C.arc a s) : E))
    (hend : ∀ a s, s = 0 ∨ s = 1 → φ (C.arc a s) = g (C.arc a s)) (i : ι) :
    φ '' ((range fun z => (C.cell i z : E)) ∩ ⋃ a, range fun s => (C.arc a s : E)) =
      (range fun z => (g (C.cell i z) : E)) ∩ ⋃ a, range fun s => (g (C.arc a s) : E) := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨z, rfl⟩, hz⟩, rfl⟩
    obtain ⟨a, s, hs⟩ := mem_iUnion.1 hz
    dsimp only at hs ⊢
    rw [← hs]
    obtain ⟨t, ht⟩ := (harc a).subset (mem_image_of_mem φ (mem_range_self s))
    refine ⟨?_, mem_iUnion.2 ⟨a, t, ht⟩⟩
    by_cases h01 : s = 0 ∨ s = 1
    · rw [hend a s h01]
      exact ⟨z, congrArg Subtype.val (congrArg g (Subtype.ext hs).symm :)⟩
    · push Not at h01
      obtain ⟨w, hw⟩ := C.arc_subset i a s h01.1 h01.2 ⟨z, (Subtype.ext hs).symm⟩
        (mem_range_self t)
      exact ⟨w, (congrArg Subtype.val (congrArg g hw) :).trans ht⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    obtain ⟨a, t, ht⟩ := mem_iUnion.1 hz
    have ht' : g (C.arc a t) = g (C.cell i z) := Subtype.ext ht
    by_cases h01 : t = 0 ∨ t = 1
    · exact ⟨C.arc a t, ⟨⟨z, congrArg Subtype.val (g.injective ht'.symm)⟩,
        mem_iUnion.2 ⟨a, mem_range_self t⟩⟩, (hend a t h01).trans ht⟩
    · push Not at h01
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (harc a).superset (mem_range_self t)
      obtain ⟨w, hw⟩ := C.arc_subset i a t h01.1 h01.2 ⟨z, g.injective ht'.symm⟩
        (mem_range_self s)
      exact ⟨C.arc a s, ⟨⟨w, congrArg Subtype.val hw⟩, mem_iUnion.2 ⟨a, mem_range_self s⟩⟩,
        hs.trans ht⟩

omit [FiniteDimensional ℝ E] in
/-- The rim of a disc is the part of the disc on the arcs. -/
theorem CellSystem.image_rim {ι κ : Type*} (F : CellSystem K.space ι κ) (i : ι) :
    (fun z => (F.cell i z : E)) '' {z | ‖(z : ℂ)‖ = 1} =
      (range fun z => (F.cell i z : E)) ∩ ⋃ a, range fun s => (F.arc a s : E) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, s, hs⟩ := F.rim_subset i z hz
    exact ⟨mem_range_self z, mem_iUnion.2 ⟨a, s, congrArg Subtype.val hs⟩⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    obtain ⟨a, s, hs⟩ := mem_iUnion.1 hz
    exact ⟨z, F.norm_eq_one_iff.2 ⟨a, s, Subtype.ext hs⟩, rfl⟩

/-- A piecewise affine map of the arcs fills over each disc. -/
theorem CellSystem.exists_disc_map {ι κ : Type*}
    (hM : TopManifold.IsTopologicalManifold 2 K.space) (C : CellSystem K.space ι κ)
    (g : K.space ≃ₜ K.space) {K₁ K₂ : SimplicialComplex ℝ E}
    (hK₁ : K₁.faces.Finite) (hs₁ : K₁.space = K.space) (hK₂ : K₂.faces.Finite)
    (hs₂ : K₂.space = K.space) (h₁ : ∀ a s, (C.arc a s : E) ∈ edgeUnion K₁)
    (h₂ : ∀ a s, (g (C.arc a s) : E) ∈ edgeUnion K₂) {φ : E → E}
    (hφS : IsPiecewiseAffineOn φ (⋃ a, range fun s => (C.arc a s : E)))
    (hφinj : InjOn φ (⋃ a, range fun s => (C.arc a s : E))) (i : ι)
    (hmaps : φ '' ((range fun z => (C.cell i z : E)) ∩ ⋃ a, range fun s => (C.arc a s : E)) =
      (range fun z => (g (C.cell i z) : E)) ∩ ⋃ a, range fun s => (g (C.arc a s) : E)) :
    ∃ f, IsPiecewiseAffineBijOn f (range fun z => (C.cell i z : E))
        (range fun z => (g (C.cell i z) : E)) ∧
      EqOn f φ ((range fun z => (C.cell i z : E)) ∩ ⋃ a, range fun s => (C.arc a s : E)) := by
  set D := C.map g
  obtain ⟨j, hj, hjr⟩ := exists_bijOn_plBall_of_space_eq hM hK₁ hs₁ (C.injective_cell i)
    fun z hz => by
      obtain ⟨a, s, hs⟩ := C.rim_subset i z hz
      exact hs ▸ h₁ a s
  obtain ⟨j', hj', hjr'⟩ := exists_bijOn_plBall_of_space_eq hM hK₂ hs₂ (D.injective_cell i)
    fun z hz => by
      obtain ⟨a, s, hs⟩ := D.rim_subset i z hz
      exact hs ▸ h₂ a s
  rw [C.image_rim i] at hjr
  rw [D.image_rim i] at hjr'
  have hb : IsPiecewiseAffineBijOn φ (j '' plSphere 1) (j' '' plSphere 1) := by
    rw [hjr, hjr']
    exact ⟨hφS.mono inter_subset_right,
      hmaps ▸ (hφinj.mono inter_subset_right).bijOn_image⟩
  obtain ⟨f, hf, he⟩ := exists_bijOn_fill hj hj' hb
  exact ⟨f, hf, hjr ▸ he⟩

omit [FiniteDimensional ℝ E] in
/-- Maps of the discs which agree with an injective map of the arcs fit to a homeomorphism. -/
theorem CellSystem.exists_glued_map {ι κ : Type*} [Finite ι] [CompactSpace K.space]
    (C : CellSystem K.space ι κ) (g : K.space ≃ₜ K.space) {φ : E → E}
    (hφinj : InjOn φ (⋃ a, range fun s => (C.arc a s : E)))
    (hmaps : ∀ i, φ '' ((range fun z => (C.cell i z : E)) ∩ ⋃ a, range fun s => (C.arc a s : E)) =
      (range fun z => (g (C.cell i z) : E)) ∩ ⋃ a, range fun s => (g (C.arc a s) : E))
    (fi : ι → E → E) (hfi : ∀ i, IsPiecewiseAffineBijOn (fi i) (range fun z => (C.cell i z : E))
      (range fun z => (g (C.cell i z) : E)))
    (hfeq : ∀ i, EqOn (fi i) φ
      ((range fun z => (C.cell i z : E)) ∩ ⋃ a, range fun s => (C.arc a s : E))) :
    ∃ (f : K.space ≃ₜ K.space) (τ : E → E), IsPiecewiseAffineOn τ K.space ∧
      (∀ x : K.space, τ x = f x) ∧ ∀ i z, (f (C.cell i z) : E) = fi i (C.cell i z) := by
  classical
  set D := C.map g
  let R : ι → Set E := fun i => range fun z => (C.cell i z : E)
  set S : Set E := ⋃ a, range fun s => (C.arc a s : E)
  let τ : E → E := fun x => if h : ∃ i, x ∈ R i then fi h.choose x else x
  have hτ : ∀ i z, τ (C.cell i z : E) = fi i (C.cell i z) := by
    intro i z
    have h : ∃ j, (C.cell i z : E) ∈ R j := ⟨i, mem_range_self z⟩
    simp only [τ, dif_pos h]
    obtain ⟨w, hw⟩ := h.choose_spec
    generalize h.choose = j at hw ⊢
    rcases eq_or_ne j i with rfl | hji
    · rfl
    · have hw' : C.cell j w = C.cell i z := Subtype.ext hw
      obtain ⟨a, s, hs⟩ := C.rim_subset i z ((mem_closedBall_zero_iff.1 z.2).eq_of_not_lt
        fun h => hji (C.eq_of_cell_eq i j z w h hw'.symm).symm)
      have hxS : (C.cell i z : E) ∈ S := mem_iUnion.2 ⟨a, s, congrArg Subtype.val hs⟩
      rw [hfeq i ⟨mem_range_self z, hxS⟩, hfeq j ⟨⟨w, hw⟩, hxS⟩]
  have hτPA : IsPiecewiseAffineOn τ K.space := by
    refine isPiecewiseAffineOn_of_finite_cover (s := R)
      (fun i => (isCompact_range (by fun_prop : Continuous fun z => (C.cell i z : E))).isClosed)
      (fun x hx => ?_) fun i => ?_
    · obtain ⟨i, z, hz⟩ := C.cover ⟨x, hx⟩
      exact mem_iUnion.2 ⟨i, z, congrArg Subtype.val hz⟩
    · refine ((hfi i).isPiecewiseAffineOn.mono inter_subset_right).congr fun x hx => ?_
      obtain ⟨z, rfl⟩ := hx.2
      exact hτ i z
  have hτR : ∀ i z, ∃ w, (D.cell i w : E) = τ (C.cell i z : E) := fun i z =>
    hτ i z ▸ (hfi i).bijOn.mapsTo (mem_range_self z)
  have hτmem : ∀ x : K.space, τ x ∈ K.space := fun x => by
    obtain ⟨i, z, rfl⟩ := C.cover x
    obtain ⟨w, hw⟩ := hτR i z
    exact hw ▸ (D.cell i w).2
  have hτinj : Function.Injective fun x : K.space => (⟨τ x, hτmem x⟩ : K.space) := by
    intro x y hxy
    have h : τ x = τ y := congrArg Subtype.val hxy
    obtain ⟨i, z, rfl⟩ := C.cover x
    obtain ⟨j, w, rfl⟩ := C.cover y
    rcases eq_or_ne i j with rfl | hij
    · rw [hτ, hτ] at h
      exact Subtype.ext ((hfi i).bijOn.injOn (mem_range_self z) (mem_range_self w) h)
    · have hback : ∀ k l u v, k ≠ l → τ (C.cell k u : E) = τ (C.cell l v : E) →
          (C.cell k u : E) ∈ S := by
        intro k l u v hkl hτe
        obtain ⟨p, hp⟩ := hτR k u
        obtain ⟨q, hq⟩ := hτR l v
        have hpq : D.cell k p = D.cell l q := Subtype.ext (hp.trans (hτe.trans hq.symm))
        obtain ⟨a, s, hs⟩ := D.rim_subset k p ((mem_closedBall_zero_iff.1 p.2).eq_of_not_lt
          fun h => hkl (D.eq_of_cell_eq k l p q h hpq))
        have hmem : τ (C.cell k u : E) ∈ (range fun z => (D.cell k z : E)) ∩
            ⋃ a, range fun s => (D.arc a s : E) :=
          ⟨⟨p, hp⟩, mem_iUnion.2 ⟨a, s, (congrArg Subtype.val hs :).trans hp⟩⟩
        obtain ⟨_, ⟨⟨u', rfl⟩, hu'⟩, hue⟩ := (hmaps k).superset hmem
        rw [hτ, ← hfeq k ⟨mem_range_self u', hu'⟩] at hue
        exact (hfi k).bijOn.injOn (mem_range_self u') (mem_range_self u) hue ▸ hu'
      have hz := hback i j z w hij h
      have hw := hback j i w z hij.symm h.symm
      rw [hτ, hτ, hfeq i ⟨mem_range_self z, hz⟩, hfeq j ⟨mem_range_self w, hw⟩] at h
      exact Subtype.ext (hφinj hz hw h)
  have hτsurj : Function.Surjective fun x : K.space => (⟨τ x, hτmem x⟩ : K.space) := fun y => by
    obtain ⟨i, z, rfl⟩ := D.cover y
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (hfi i).bijOn.surjOn (mem_range_self z)
    exact ⟨C.cell i w, Subtype.ext ((hτ i w).trans hw)⟩
  let f : K.space ≃ₜ K.space :=
    ((hτPA.1.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk hτmem
      ).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hτinj, hτsurj⟩)
  have hf : ∀ x : K.space, (f x : E) = τ x := fun x => rfl
  exact ⟨f, τ, hτPA, fun x => (hf x).symm, fun i z => (hf _).trans (hτ i z)⟩

/-- **The piecewise affine map of a straight cell system**: up to an isotopy, `g` is piecewise
affine.  The isotopy fixes given arcs where `g` is piecewise affine. -/
theorem CellSystem.exists_piecewiseAffine {ι κ : Type*} [Finite ι] [Finite κ]
    (hK : K.faces.Finite) (hM : TopManifold.IsTopologicalManifold 2 K.space)
    (C : CellSystem K.space ι κ) (g : K.space ≃ₜ K.space) {K₁ K₂ : SimplicialComplex ℝ E}
    (hK₁ : K₁.faces.Finite) (hs₁ : K₁.space = K.space) (hK₂ : K₂.faces.Finite)
    (hs₂ : K₂.space = K.space) (h₁ : ∀ a s, (C.arc a s : E) ∈ edgeUnion K₁)
    (h₂ : ∀ a s, (g (C.arc a s) : E) ∈ edgeUnion K₂) {P : Set κ} {σ : E → E}
    (hσ : ∀ a ∈ P, IsPiecewiseAffineOn σ (range fun s => (C.arc a s : E)))
    (hσg : ∀ a ∈ P, ∀ s, σ (C.arc a s) = g (C.arc a s)) {G : Subgroup (K.space ≃ₜ K.space)}
    (hG : ∀ k : K.space ≃ₜ K.space, (∀ a ∈ P, ∀ s, k (C.arc a s) = C.arc a s) → k ∈ G) :
    ∃ (k : K.space ≃ₜ K.space) (τ : E → E), IsotopicThrough G k 1 ∧
      IsPiecewiseAffineOn τ K.space ∧ ∀ x : K.space, τ x = g (k x) := by
  have : CompactSpace K.space := isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  obtain ⟨φ, hφS, hφinj, hφarc, hφend⟩ := C.exists_arcs_map g hK₁ hK₂ h₁ h₂ hσ hσg
  have hmaps := C.image_inter_arcs g hφarc fun a s hs => hφend a s (.inr hs)
  choose fi hfi hfeq using fun i =>
    C.exists_disc_map hM g hK₁ hs₁ hK₂ hs₂ h₁ h₂ hφS hφinj i (hmaps i)
  obtain ⟨f, τ, hτPA, hτf, hf⟩ := C.exists_glued_map g hφinj hmaps fi hfi hfeq
  have harc : ∀ a s, (f (C.arc a s) : E) = φ (C.arc a s) := fun a s => by
    obtain ⟨i, z, hz⟩ := C.cover (C.arc a s)
    rw [← hz, hf, hfeq i ⟨mem_range_self z, mem_iUnion.2 ⟨a, s, by rw [hz]⟩⟩]
  have hfix : ∀ a s, a ∈ P ∨ s = 0 ∨ s = 1 → (g⁻¹ * f) (C.arc a s) = C.arc a s := fun a s hs =>
    g.symm_apply_eq.2 (Subtype.ext ((harc a s).trans (hφend a s hs)))
  refine ⟨g⁻¹ * f, τ, C.isotopicThrough_one (g⁻¹ * f) (fun i => ?_) (fun a => ?_)
    (fun a s hs => hfix a s (.inr hs)) fun k hk => hG k fun a ha => hk a fun s =>
      hfix a s (.inl ha), hτPA, fun x => (hτf x).trans (congrArg Subtype.val
        (g.apply_symm_apply (f x)).symm)⟩
  · rw [show ⇑(g⁻¹ * f) = g.symm ∘ f from rfl, image_comp]
    have himg : f '' range (C.cell i) = g '' range (C.cell i) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨w, hw⟩ := (hfi i).bijOn.mapsTo (mem_range_self z)
        exact ⟨C.cell i w, mem_range_self w, Subtype.ext (hw.trans (hf i z).symm)⟩
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (hfi i).bijOn.surjOn (mem_range_self z)
        exact ⟨C.cell i w, mem_range_self w, Subtype.ext ((hf i w).trans hw)⟩
    rw [himg]
    exact g.toEquiv.symm_image_image _
  · rw [show ⇑(g⁻¹ * f) = g.symm ∘ f from rfl, image_comp]
    have himg : f '' range (C.arc a) = g '' range (C.arc a) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        obtain ⟨t, ht⟩ := (hφarc a).subset (mem_image_of_mem φ (mem_range_self s))
        exact ⟨C.arc a t, mem_range_self t, Subtype.ext (ht.trans (harc a s).symm)⟩
      · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (hφarc a).superset (mem_range_self t)
        exact ⟨C.arc a s, mem_range_self s, Subtype.ext ((harc a s).trans hs)⟩
    rw [himg]
    exact g.toEquiv.symm_image_image _

end NormalSurfaces.Conjugacy

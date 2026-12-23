/-
Every homeomorphism of a listed surface is isotopic to a piecewise affine one.
-/
import Canon.Lemmas.Topology.IsotopyClassesConj
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Cells
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.PAMap
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Straighten

/-!
# Homeomorphisms of a listed surface are isotopic to piecewise affine ones

Once the arcs of the cell system are straight, they and their images run in the edges of two
subdivisions, and the piecewise affine map of the cell system is isotopic to the homeomorphism.  The
isotopy fixes the boundary if the homeomorphism is piecewise affine there.

## Main results

* `NormalSurfaces.Conjugacy.exists_isPiecewiseAffineOn_isotopic`.
* `NormalSurfaces.Conjugacy.exists_isotopy_boundarySides`: the relative version.
-/

open Set Homeomorph Canon Manifold3

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-- A homeomorphism with straight arcs is piecewise affine up to an isotopy, which fixes given arcs
where the homeomorphism is piecewise affine. -/
theorem exists_isPiecewiseAffineOn_of_inSegments
    (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
    {k : (listComplex c).space ≃ₜ (listComplex c).space}
    (hk : ∀ a : CutArc c, InSegments (listComplex c)
      ((fun x : (listComplex c).space => (k x : Fin (c.1 + 1) → ℝ)) ''
        {x | (x : Fin (c.1 + 1) → ℝ) ∈ arcPoint a '' Icc 0 1}))
    {P : Set (CutArc c)} {σ : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ}
    (hσ : ∀ a ∈ P, IsPiecewiseAffineOn σ (arcPoint a '' Icc 0 1))
    (hσk : ∀ a ∈ P, ∀ x : (listComplex c).space,
      (x : Fin (c.1 + 1) → ℝ) ∈ arcPoint a '' Icc 0 1 → σ x = k x)
    {G : Subgroup ((listComplex c).space ≃ₜ (listComplex c).space)}
    (hG : ∀ g : (listComplex c).space ≃ₜ (listComplex c).space,
      (∀ a ∈ P, ∀ x : (listComplex c).space,
        (x : Fin (c.1 + 1) → ℝ) ∈ arcPoint a '' Icc 0 1 → g x = x) → g ∈ G) :
    ∃ (u : (listComplex c).space ≃ₜ (listComplex c).space)
      (τ : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ), IsotopicThrough G u 1 ∧
      IsPiecewiseAffineOn τ (listComplex c).space ∧ ∀ x : (listComplex c).space, τ x = k (u x) := by
  classical
  have hK := finite_faces_listComplex c
  obtain ⟨C, hC, -⟩ := exists_cellSystem hM
  have := Fintype.ofFinite (CutArc c)
  choose S hS hSsub using hk
  obtain ⟨K₁, hK₁, hsd₁, he₁⟩ := exists_subdivision_edges hK
    (Finset.univ.image fun a : CutArc c => (arcPoint a 0, arcPoint a 1)) fun p hp => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
      exact segment_arcPoint_subset a
  obtain ⟨K₂, hK₂, hsd₂, he₂⟩ := exists_subdivision_edges hK (Finset.univ.biUnion S) fun p hp => by
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hp
    exact hS a p ha
  have harc : ∀ a s, (C.arc a s : Fin (c.1 + 1) → ℝ) ∈ arcPoint a '' Icc 0 1 := fun a s =>
    ⟨s, s.2, (hC a s).symm⟩
  refine C.exists_piecewiseAffine hK hM k hK₁ hsd₁.space_eq hK₂
    hsd₂.space_eq (fun a s => hC a s ▸ he₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (arcPoint_mem_segment a s.2.1 s.2.2))
    (fun a s => ?_) (fun a ha => (hσ a ha).mono (range_subset_iff.2 (harc a)))
    (fun a ha s => hσk a ha _ (harc a s)) fun g hg => hG g fun a ha x ⟨s, hs, hx⟩ => ?_
  · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (hSsub a ⟨C.arc a s, harc a s, rfl⟩)
    exact he₂ p (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hp⟩) hx
  · rw [← show C.arc a ⟨s, hs⟩ = x from Subtype.ext ((hC a ⟨s, hs⟩).trans hx)]
    exact hg a ha _

/-- **Every homeomorphism of a listed surface is isotopic to a piecewise affine one.** -/
theorem exists_isPiecewiseAffineOn_isotopic
    (hM : TopManifold.IsTopologicalManifold 2 (tetrahedraSpace c))
    (h : tetrahedraSpace c ≃ₜ tetrahedraSpace c) :
    ∃ (f : tetrahedraSpace c ≃ₜ tetrahedraSpace c)
      (τ : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ),
      IsotopicThrough ⊤ f h ∧ IsPiecewiseAffineOn τ (tetrahedraSpace c) ∧
      ∀ x : tetrahedraSpace c, τ x = f x := by
  suffices ∀ X, (listComplex c).space = X → TopManifold.IsTopologicalManifold 2 X →
      ∀ h : X ≃ₜ X, ∃ (f : X ≃ₜ X) (τ : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ),
        IsotopicThrough ⊤ f h ∧ IsPiecewiseAffineOn τ X ∧ ∀ x : X, τ x = f x from
    this _ (space_listComplex c) hM h
  rintro _ rfl hM h
  obtain ⟨k, hk, hseg⟩ := exists_straightened hM h (G := ⊤) fun _ _ => Subgroup.mem_top _
  obtain ⟨u, τ, hu, hτ, hτu⟩ := exists_isPiecewiseAffineOn_of_inSegments hM hseg (P := ∅)
    (σ := id) (by simp) (by simp) (G := ⊤) fun _ _ => Subgroup.mem_top _
  refine ⟨k * u, τ, ?_, hτ, hτu⟩
  have hkh := hk.mul (IsotopicThrough.refl (Subgroup.mem_top h))
  rw [inv_mul_cancel_right, one_mul] at hkh
  simpa using hkh.mul hu

/-- **Relative to the boundary, homeomorphisms of a listed surface are isotopic to piecewise affine
ones**: one that is piecewise affine on the boundary becomes so everywhere by an isotopy of the
surface that fixes the boundary. -/
theorem exists_isotopy_boundarySides
    (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
    (h : (listComplex c).space ≃ₜ (listComplex c).space)
    {σ : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ}
    (hσ : IsPiecewiseAffineOn σ ((listComplex c).space ∩ boundarySides c))
    (hσh : ∀ x : (listComplex c).space, (x : Fin (c.1 + 1) → ℝ) ∈ boundarySides c → σ x = h x) :
    ∃ (F : C(unitInterval × (listComplex c).space, (listComplex c).space))
      (τ : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ),
      (∀ x, F (0, x) = x) ∧ (∀ t, ∃ g : (listComplex c).space ≃ₜ (listComplex c).space,
        (∀ x : (listComplex c).space, (x : Fin (c.1 + 1) → ℝ) ∈ boundarySides c → g x = x) ∧
        ∀ x, g x = F (t, x)) ∧
      IsPiecewiseAffineOn τ (listComplex c).space ∧
      ∀ x : (listComplex c).space, τ x = F (1, h x) := by
  let G : Subgroup ((listComplex c).space ≃ₜ (listComplex c).space) :=
    { carrier := {g | ∀ x : (listComplex c).space,
        (x : Fin (c.1 + 1) → ℝ) ∈ boundarySides c → g x = x}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {f _} hf hg x hx => (congrArg f (hg x hx)).trans (hf x hx)
      inv_mem' := fun {f} hf x hx => f.symm_apply_eq.2 (hf x hx).symm }
  obtain ⟨k, hk, hseg⟩ := exists_straightened hM h (G := G) fun _ hg => hg
  have hkh : ∀ x : (listComplex c).space, (x : Fin (c.1 + 1) → ℝ) ∈ boundarySides c → k x = h x :=
    fun x hx => by
      have e := hk.mem_left (h x) ((apply_mem_boundarySides_iff hM h).2 hx)
      rwa [Homeomorph.mul_apply, show h⁻¹ (h x) = x from h.symm_apply_apply x] at e
  have hmem : ∀ a ∈ range (Sum.inr ∘ Sum.inr : _ → CutArc c),
      arcPoint a '' Icc 0 1 ⊆ (listComplex c).space ∩ boundarySides c := by
    rintro _ ⟨p, rfl⟩ _ ⟨s, hs, rfl⟩
    exact ⟨arcPoint_mem _ hs.1 hs.2, arcPoint_mem_boundarySides p s⟩
  obtain ⟨u, τ, hu, hτ, hτu⟩ := exists_isPiecewiseAffineOn_of_inSegments hM hseg (σ := σ)
    (fun a ha => hσ.mono (hmem a ha))
    (fun a ha x hx => (hσh x (hmem a ha hx).2).trans
      (congrArg Subtype.val (hkh x (hmem a ha hx).2).symm))
    (G := G) fun g hg x hx => by
      obtain ⟨p, hp⟩ := exists_mem_arcPoint x.2 hx
      exact hg _ ⟨p, rfl⟩ x hp
  have hu' := hu.conj_of_forall (G' := G) h fun g hg x hx => by
    show h (g (h.symm x)) = x
    rw [hg _ ((apply_mem_boundarySides_iff hM h).1 (by rwa [h.apply_symm_apply])),
      h.apply_symm_apply]
  rw [mul_one, mul_inv_cancel] at hu'
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 (hk.mul_one hu').symm
  refine ⟨F, τ, h0, hF, hτ, fun x => (hτu x).trans (congrArg Subtype.val ?_)⟩
  rw [h1]
  show k (u x) = k (h.symm (h (u (h.symm (h x)))))
  rw [h.symm_apply_apply, h.symm_apply_apply]

end NormalSurfaces.Conjugacy

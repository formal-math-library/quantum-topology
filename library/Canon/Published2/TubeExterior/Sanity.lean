/-
Tests for tubular neighbourhoods and exteriors of framed links.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Links2.TubeExterior.BoundaryTori
import Canon.Lemmas.Links2.TubeExterior.HoledTorus
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.Exterior
import Canon.Published2.TubeExterior

/-!
# Tests for exteriors of framed links

The closed and the open tubular neighbourhood of a link and their complement agree with those of the
library for a tube of a link in a 3-manifold.  The example of an exterior is the disc with two holes
times the circle, the exterior of two circles parallel to the core of the solid torus.  An exterior
is determined by the framed link, up to a diffeomorphism that respects the ends.  Its incoming end
is identified with standard tori as an oriented surface.  Its space is an exterior of the link in
the library's sense.
-/

namespace Published2.TubeExterior.Sanity

open BordismB Set Function HoledTorus
open scoped Manifold ContDiff ComplexConjugate

/-! ### Tubular neighbourhoods -/

/-- The closed solid torus in the open one. -/
theorem mem_closedTubes_id (p : Circle × ℂ) :
    p ∈ closedTubes (fun _ : Unit => (id : Circle × ℂ → _)) ↔ ‖p.2‖ ≤ 1 := by
  simp [closedTubes]

/-- The open unit disc bundle in the open solid torus. -/
theorem mem_openTubes_id (p : Circle × ℂ) :
    p ∈ openTubes (fun _ : Unit => (id : Circle × ℂ → _)) ↔ ‖p.2‖ < 1 := by
  simp [openTubes]

/-- A tube of a link read on the circle times the plane. -/
noncomputable def ofTube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) (i : Fin n) (p : Circle × ℂ) : M :=
  T i (Complex.arg p.1, p.2)

section Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

theorem ofTube_exp (T : Knot.Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    ofTube T i (Circle.exp t, w) = T i (t, w) := by
  rw [ofTube, Circle.coe_exp]
  exact T.apply_arg_exp i t w

/-- The closed tubular neighbourhood is that of the library. -/
theorem closedTubes_ofTube (T : Knot.Tube L) : closedTubes (ofTube T) = T.closedTube := by
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(_, p.2), ⟨trivial, mem_closedBall_zero_iff.2 hp⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(Circle.exp p.1, p.2), mem_closedBall_zero_iff.1 hp.2, ofTube_exp T i p.1 p.2⟩

/-- The complement of the open tubular neighbourhood is the exterior of the library. -/
theorem compl_openTubes_ofTube (T : Knot.Tube L) : (openTubes (ofTube T))ᶜ = T.exterior := by
  refine congrArg _ (iUnion_congr fun i => Subset.antisymm ?_ ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(_, p.2), ⟨trivial, mem_ball_zero_iff.2 hp⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(Circle.exp p.1, p.2), mem_ball_zero_iff.1 hp.2, ofTube_exp T i p.1 p.2⟩

end Tube

/-! ### Exteriors -/

/-- The disc with two holes times the circle is the exterior of two framed circles in the solid
torus. -/
theorem isExterior_holedTorus : IsExterior tubes tori inclusion where
  isFramed := ⟨isOpenFamily_tubes, isLocalDiffeomorph_tubes⟩
  preserves_tubes := preserves_tubes
  injective := injective_inclusion
  range_eq := range_inclusion
  contMDiff := contMDiff_inclusion
  contMDiffAt_of_comp := contMDiffAt_of_inclusion
  preserves := preserves_inclusion
  inEnd := inclusion_inEnd
  outEnd := inclusion_outEnd

/-- The solid tori reflected in every normal plane of the link frame it against the orientation.
They have no exterior, whatever the identification of the boundary tori. -/
theorem not_isExterior_reflected
    (θ : (flatTorus.sum flatTorus).carrier ≃ Fin 2 × Circle × Circle) :
    ¬ IsExterior (fun i p => tubes i (p.1, conj p.2)) θ inclusion := fun h => by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => conj w) 0 :=
    Complex.conjCLE.differentiableAt.mdifferentiableAt
  have h1 : (Surface.circleOrientation.prod PlanarDomain.planeOrientation).PreservesAt
      (Surface.circleOrientation.prod PlanarDomain.planeOrientation)
      (Prod.map id fun w : ℂ => conj w) ((1, 0) : Circle × ℂ) :=
    (preserves_tubes 0 _).of_comp_left (h.preserves_tubes 0 (1, 0))
      ((isLocalDiffeomorph_tubes 0).contMDiff.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMap hd)
  refine Manifold.Orientation.PreservesAt.not_neg (h1.snd_of_prodMap
    (Surface.circleOrientation.preservesAt_id _) ?_ mdifferentiableAt_id hd)
    (PlanarDomain.preservesAt_neg_conj 0)
  rw [mfderiv_eq_fderiv]
  exact Complex.conjCLE.fderiv (x := 0) ▸ Complex.conjCLE.bijective

variable {κ : Type*} {T T' N : ClosedOrientedManifold 2}
  {W : BordismB (ClosedOrientedManifold.empty 2) N} {X : BordismB T N} {X' : BordismB T' N}
  {ν : κ → Circle × ℂ → W.carrier} {θ : T.carrier ≃ κ × Circle × Circle}
  {θ' : T'.carrier ≃ κ × Circle × Circle} {ι : X.carrier → W.carrier} {ι' : X'.carrier → W.carrier}

/-- A framed link has only one exterior. -/
theorem exists_diffeomorph (h : IsExterior ν θ ι) (h' : IsExterior ν θ' ι') :
    ∃ ψ : X.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ X'.carrier, X.orientation.Preserves X'.orientation ψ ∧
      (∀ x, ι' (ψ x) = ι x) ∧ (∀ t, ψ (X.inEnd t) = X'.inEnd (θ'.symm (θ t))) ∧
        ∀ y, ψ (X.outEnd y) = X'.outEnd y := by
  have hr : range ι = range ι' := h.range_eq.trans h'.range_eq.symm
  choose f hf using fun x => hr.subset (mem_range_self x)
  choose g hg using fun x => hr.superset (mem_range_self x)
  have hf' : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ f := fun x => h'.contMDiffAt_of_comp _ f x (by
    rw [show ι' ∘ f = ι from funext hf]
    exact h.contMDiff x)
  have hg' : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ g := fun x => h.contMDiffAt_of_comp _ g x (by
    rw [show ι ∘ g = ι' from funext hg]
    exact h'.contMDiff x)
  refine ⟨⟨⟨f, g, fun x => h.injective ((hg _).trans (hf x)),
    fun x => h'.injective ((hf _).trans (hg x))⟩, hf', hg'⟩, fun x => ?_, hf,
    fun t => h'.injective ((hf _).trans ?_), fun y => h'.injective ((hf _).trans ?_)⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (f := f) (g := ι') (h'.preserves _) ?_
      (h'.contMDiff.mdifferentiable (by simp) _) (hf'.mdifferentiable (by simp) _)
    rw [show ι' ∘ f = ι from funext hf]
    exact h.preserves x
  · rw [h'.inEnd, θ'.apply_symm_apply, h.inEnd]
  · rw [h'.outEnd, h.outEnd]

/-- Different points of the solid tori are different points of the manifold. -/
theorem eq_of_tubes_eq (h : IsExterior ν θ ι) {i j : κ} {p q : Circle × ℂ} (hpq : ν i p = ν j q) :
    (i, p) = (j, q) :=
  h.injective_tubes hpq

/-- The identification of the incoming end with standard tori is smooth, and so is its inverse. -/
theorem isLocalDiffeomorph_tori (h : IsExterior ν θ ι) :
    IsLocallyConstant (fun t => (θ t).1) ∧
      IsLocalDiffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ fun t => (θ t).2 :=
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 h.eventually_component_eq, h.isLocalDiffeomorph_tori⟩

/-- The orientation and the framing identify the incoming end with standard tori as an oriented
surface. -/
theorem preserves_tori (h : IsExterior ν θ ι) :
    T.orientation.Preserves Surface.torusOrientation fun t => (θ t).2 :=
  h.preserves_tori

/-- The link has finitely many components. -/
theorem finite_components (h : IsExterior ν θ ι) : Finite κ :=
  h.finite_components

/-- The identification of the boundary tori is determined by the framing. -/
theorem eq_of_isExterior {θ' : T.carrier ≃ κ × Circle × Circle} (h : IsExterior ν θ ι)
    (h' : IsExterior ν θ' ι) : θ = θ' := by
  refine Equiv.ext fun t => ?_
  have h1 := eq_of_tubes_eq h ((h.inEnd t).symm.trans (h'.inEnd t))
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Prod.ext (Circle.ext h1.2.2) h1.2.1)

/-- The components of the link are not in the exterior. -/
theorem core_notMem_range (h : IsExterior ν θ ι) (i : κ) (z : Circle) : ν i (z, 0) ∉ range ι := by
  rw [h.range_eq]
  exact fun hz => hz (mem_iUnion.2 ⟨i, (z, 0), by simp, rfl⟩)

/-- The closed tubular neighbourhood meets the exterior in the incoming end, the boundary tori. -/
theorem closedTubes_inter_range (h : IsExterior ν θ ι) :
    closedTubes ν ∩ range ι = range fun t => ι (X.inEnd t) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hx'⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    have h1 : ‖p.2‖ = 1 := hp.antisymm (not_lt.1 fun hlt =>
      h.range_eq.subset hx' (mem_iUnion.2 ⟨i, p, hlt, rfl⟩))
    refine ⟨θ.symm (i, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩, p.1), ?_⟩
    exact (h.inEnd _).trans (by rw [θ.apply_symm_apply])
  · rintro _ ⟨t, rfl⟩
    refine ⟨?_, mem_range_self _⟩
    exact mem_iUnion.2 ⟨(θ t).1, _, (Circle.norm_coe _).le, (h.inEnd t).symm⟩

/-- The closed tubular neighbourhood and the exterior fill the manifold. -/
theorem closedTubes_union_range (h : IsExterior ν θ ι) : closedTubes ν ∪ range ι = univ := by
  rw [h.range_eq, eq_univ_iff_forall]
  refine fun x => or_iff_not_imp_right.2 fun hx => ?_
  obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 (not_notMem.1 hx)
  exact mem_iUnion.2 ⟨i, p, le_of_lt (b := (1 : ℝ)) hp, hpx⟩

/-- The space of the bordism is an exterior, in the library's sense, of the link formed by the cores
of the solid tori. -/
theorem isExterior_carrier {n : ℕ} {ν : Fin n → Circle × ℂ → W.carrier}
    {θ : T.carrier ≃ Fin n × Circle × Circle} (h : IsExterior ν θ ι) :
    Manifold3.IsExterior {x | ∃ i z, ν i (z, 0) = x} X.carrier where
  isTopologicalManifold_ambient := TopManifold.isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  exists_tubes := by
    have hν := h.isFramed.1
    refine ⟨n, fun p => ν p.1 p.2, .of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_, ?_,
      ⟨?_⟩⟩
    · exact continuous_prod_of_discrete_left.2 fun i => (hν.isOpenEmbedding i).continuous
    · exact fun p q hpq => eq_of_tubes_eq h hpq
    · have hU' : (fun p : Fin n × Circle × ℂ => ν p.1 p.2) '' U =
          ⋃ i, ν i '' (Prod.mk i ⁻¹' U) := by
        ext x
        simp
      rw [hU']
      exact isOpen_iUnion fun i =>
        (hν.isOpenEmbedding i).isOpenMap _ (hU.preimage (Continuous.prodMk_right i))
    · ext x
      simp
    · refine (h.contMDiff.continuous.isClosedEmbedding h.injective).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (h.range_eq.trans (congrArg _ ?_)))
      ext x
      simp [openTubes]

/-- The exterior of a link without components is the whole manifold. -/
theorem isExterior_id (ν : Fin 0 → Circle × ℂ → W.carrier) :
    IsExterior (X := W) ν (Equiv.equivOfIsEmpty _ _) id where
  isFramed := ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  preserves_tubes i := i.elim0
  injective := injective_id
  range_eq := by simp [openTubes]
  contMDiff := contMDiff_id
  contMDiffAt_of_comp := by
    intros
    assumption
  preserves := W.orientation.preservesAt_id
  inEnd t := isEmptyElim t
  outEnd _ := rfl

/-- Every exterior of a link without components is the whole manifold. -/
theorem surjective_of_isExterior {ν : Fin 0 → Circle × ℂ → W.carrier}
    {θ : T.carrier ≃ Fin 0 × Circle × Circle} (h : IsExterior ν θ ι) : Surjective ι :=
  range_eq_univ.1 (h.range_eq.trans (by simp [openTubes]))

/-- A manifold is not the exterior of a link with a component in it. -/
theorem not_isExterior_id [Nonempty κ] {ν : κ → Circle × ℂ → W.carrier}
    {θ : (ClosedOrientedManifold.empty 2).carrier ≃ κ × Circle × Circle} :
    ¬ IsExterior (X := W) ν θ id := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  exact fun h => core_notMem_range h i 1 (mem_range_self _)

end Published2.TubeExterior.Sanity

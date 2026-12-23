import Canon.Other.Proofs.Lemmas.Algebra.LagrangianRelation
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.FundamentalChain
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Manifold.Surface.CupForm

/-!
# The classes of the boundary of a bordism that extend inside

The first cohomology of a bordism between surfaces restricts to that of its two ends, and its
image is a linear relation between them. The cup forms of the ends agree on it, by Stokes.
-/

noncomputable section

open scoped Manifold

namespace Canon.Bordism

open FiniteGauge

variable {X Y : ClosedOrientedManifold 2}

/-- The restrictions of a class of a bordism to its incoming and outgoing boundary. -/
def boundaryRestriction (W : Bordism X Y) :
    RealFirstCohomology W.carrier →ₗ[ℝ]
      RealFirstCohomology X.carrier × RealFirstCohomology Y.carrier :=
  (RealFirstCohomology.map (inInclusion W)).prod (RealFirstCohomology.map (outInclusion W))

/-- The relation between the boundary classes that have a common extension to the bordism. -/
def boundaryRelation (W : Bordism X Y) :
    Submodule ℝ (RealFirstCohomology X.carrier × RealFirstCohomology Y.carrier) :=
  LinearMap.range W.boundaryRestriction

/-- Two boundary classes are related exactly when they have a common extension. -/
theorem mem_boundaryRelation {W : Bordism X Y}
    {p : RealFirstCohomology X.carrier × RealFirstCohomology Y.carrier} :
    p ∈ W.boundaryRelation ↔ ∃ u, RealFirstCohomology.map (inInclusion W) u = p.1 ∧
      RealFirstCohomology.map (outInclusion W) u = p.2 := by
  simp [boundaryRelation, boundaryRestriction, Prod.ext_iff]

/-- The relation is isotropic: by Stokes the cup products on the two ends of two classes of the
bordism have one value. -/
theorem cupForm_eq_of_extension (W : Bordism X Y) (u v : RealFirstCohomology W.carrier) :
    X.cupForm (RealFirstCohomology.map (inInclusion W) u)
        (RealFirstCohomology.map (inInclusion W) v) =
      Y.cupForm (RealFirstCohomology.map (outInclusion W) u)
        (RealFirstCohomology.map (outInclusion W) v) := by
  obtain ⟨zX, hX⟩ := exists_isFundamentalCycle (m := 1) X.orientation
  obtain ⟨zY, hY⟩ := exists_isFundamentalCycle (m := 1) Y.orientation
  obtain ⟨c, -, hc⟩ := W.exists_isFundamentalCycle_boundary_eq hX hY
  obtain ⟨a, ha⟩ := exists_cochain_eq_cycleClass u
  obtain ⟨b, hb⟩ := exists_cochain_eq_cycleClass v
  have h := evalChain_realCupCochain_boundary (isRealOneCocycle_of_cycleClass ha)
    (isRealOneCocycle_of_cycleClass hb) c
  have hpull : ∀ {S : Type} [TopologicalSpace S] (f : C(S, W.carrier)) (z : singularChains S 2),
      evalChain (realCupCochain a b) (pushChain f 2 z) =
        evalChain (realCupCochain (fun σ : SingularSimplex S 1 => a (f.comp σ))
          fun σ : SingularSimplex S 1 => b (f.comp σ)) z :=
    fun {S} _ f z => DFunLike.congr_fun
      (singularChains_addHom_ext (f := (evalChain (realCupCochain a b)).comp (pushChain f 2))
        fun σ => by
          simp only [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain]
          rfl) z
  rw [hc, map_sub, hpull, hpull, sub_eq_zero] at h
  rw [X.cupForm_eq_evalChain hX (RealFirstCohomology.IsRepresentedBy.map ha _)
      (RealFirstCohomology.IsRepresentedBy.map hb _),
    Y.cupForm_eq_evalChain hY (RealFirstCohomology.IsRepresentedBy.map ha _)
      (RealFirstCohomology.IsRepresentedBy.map hb _)]
  exact h.symm

/-- The relation lies in its orthogonal for the form `-ω ⊕ ω'`. -/
theorem boundaryRelation_le_orthogonal (W : Bordism X Y) :
    W.boundaryRelation ≤
      (relationForm X.cupForm Y.cupForm).orthogonal W.boundaryRelation := by
  rintro p hp q hq
  obtain ⟨u, hu, hu'⟩ := mem_boundaryRelation.1 hp
  obtain ⟨v, hv, hv'⟩ := mem_boundaryRelation.1 hq
  rw [relationForm_apply, ← hu, ← hu', ← hv, ← hv', W.cupForm_eq_of_extension, neg_add_cancel]

variable {Z : ClosedOrientedManifold 2}

/-- The relation of a composite bordism is the composite of the relations: classes on the two
pieces that agree on the seam glue. -/
theorem boundaryRelation_comp (W : Bordism X Y) (V : Bordism Y Z) :
    (W.comp V).boundaryRelation = relationComp W.boundaryRelation V.boundaryRelation := by
  let l : C(W.carrier, (W.comp V).carrier) := ⟨(W.gluing V).inl, (W.gluing V).continuous_inl⟩
  let r : C(V.carrier, (W.comp V).carrier) := ⟨(W.gluing V).inr, (W.gluing V).continuous_inr⟩
  have hin : inInclusion (W.comp V) = l.comp (inInclusion W) := rfl
  have hout : outInclusion (W.comp V) = r.comp (outInclusion V) := rfl
  have hseam : l.comp (outInclusion W) = r.comp (inInclusion V) :=
    ContinuousMap.ext fun y => (W.gluing V).inl_collar_zero y
  have hmap : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
      (f : C(B, C)) (g : C(A, B)) (u : RealFirstCohomology C),
      RealFirstCohomology.map (f.comp g) u =
        RealFirstCohomology.map g (RealFirstCohomology.map f u) := fun f g u =>
    AddMonoidHom.ext fun x => congrArg u (singularHomologyMap_comp f g x)
  ext p
  rw [mem_boundaryRelation, mem_relationComp]
  constructor
  · rintro ⟨u, h₁, h₂⟩
    refine ⟨RealFirstCohomology.map (outInclusion W) (RealFirstCohomology.map l u),
      mem_boundaryRelation.2 ⟨_, ?_, rfl⟩, mem_boundaryRelation.2
        ⟨RealFirstCohomology.map r u, ?_, ?_⟩⟩
    · rw [← hmap, ← hin]; exact h₁
    · rw [← hmap, ← hmap, hseam]
    · rw [← hmap, ← hout]; exact h₂
  · rintro ⟨y, hW, hV⟩
    obtain ⟨u, hu₁, hu₂⟩ := mem_boundaryRelation.1 hW
    obtain ⟨v, hv₁, hv₂⟩ := mem_boundaryRelation.1 hV
    obtain ⟨w, hw₁, hw₂⟩ := (W.gluing V).exists_hom_extension (A := ℝ) u v (outInclusion W)
      (inInclusion V) (fun _ => rfl) (fun _ => rfl)
      fun x => DFunLike.congr_fun (hu₂.trans hv₁.symm) x
    let w' : RealFirstCohomology (W.comp V).carrier := w
    have hl : RealFirstCohomology.map l w' = u := AddMonoidHom.ext hw₁
    have hr : RealFirstCohomology.map r w' = v := AddMonoidHom.ext hw₂
    exact ⟨w', (hmap l (inInclusion W) w').trans
        ((congrArg _ hl).trans hu₁),
      (hmap r (outInclusion V) w').trans ((congrArg _ hr).trans hv₂)⟩

end Canon.Bordism

end

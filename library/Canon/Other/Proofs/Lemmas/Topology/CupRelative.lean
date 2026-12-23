import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties

/-!
# Cup products of classes that vanish on a subspace

A first cohomology class that vanishes on an embedded subspace has a representative cocycle that
is zero on the simplices in it. On a chain with boundary in the subspace the cup product of two
classes is independent of such representatives, and against a coboundary it is read on the
boundary.
-/

noncomputable section

open Set Topology

namespace Canon

variable {A X : Type} [TopologicalSpace A] [TopologicalSpace X]

/-- A class that vanishes on an embedded subspace has a representative that is zero on the
simplices in it. -/
theorem exists_isRepresentedBy_null {e : C(A, X)} (he : IsEmbedding e)
    {u : RealFirstCohomology X} (hu : RealFirstCohomology.map e u = 0) :
    ∃ a, u.IsRepresentedBy a ∧
      ∀ σ : SingularSimplex X 1, range σ ⊆ range e → a σ = 0 := by
  obtain ⟨a, ha⟩ := exists_cochain_eq_cycleClass u
  obtain ⟨f, hf⟩ := exists_eq_sub_vertex
    (a := fun σ : SingularSimplex A 1 ↦ a (e.comp σ)) fun z hz ↦ by
      have h := (RealFirstCohomology.IsRepresentedBy.map ha e) ⟨z, hz⟩
      rw [hu] at h
      exact h
  let g : SingularSimplex X 0 → ℝ := Function.extend (fun ρ ↦ e.comp ρ) f 0
  have hg : ∀ ρ, g (e.comp ρ) = f ρ := Function.Injective.extend_apply
    (fun _ _ h ↦ ContinuousMap.ext fun t ↦ he.injective (DFunLike.congr_fun h t)) _ _
  refine ⟨fun σ ↦ a σ - (g (σ.vertex 1) - g (σ.vertex 0)), fun z ↦ ?_, fun σ hσ ↦ ?_⟩
  · have e' : evalChain (fun σ : SingularSimplex X 1 ↦
        a σ - (g (σ.vertex 1) - g (σ.vertex 0))) =
        evalChain a - (evalChain g).comp (singularBoundary X 0) :=
      singularChains_addHom_ext fun σ ↦ by simp [σ.singularBoundary_eq_vertex]
    rw [e', AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      show singularBoundary X 0 z.1 = 0 from z.2, map_zero, sub_zero, ha z]
  · obtain ⟨ρ, rfl⟩ : ∃ ρ, e.comp ρ = σ := by
      refine ⟨(⟨he.toHomeomorph.symm, he.toHomeomorph.symm.continuous⟩ : C(range e, A)).comp
        ⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun t ↦ ?_⟩
      exact congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨σ t, hσ ⟨t, rfl⟩⟩)
    have hv : ∀ i, SingularSimplex.vertex (e.comp ρ) i = e.comp (SingularSimplex.vertex ρ i) :=
      fun i ↦ rfl
    have h := hf ρ
    simp only [hv, hg]
    linarith

/-- The evaluation of a cup product on a pushed chain. -/
theorem evalChain_cup_pushChain (f : C(A, X)) (a b : SingularSimplex X 1 → ℝ)
    (c : singularChains A 2) :
    evalChain (realCupCochain a b) (pushChain f 2 c) =
      evalChain (realCupCochain (fun σ : SingularSimplex A 1 ↦ a (f.comp σ))
        fun σ : SingularSimplex A 1 ↦ b (f.comp σ)) c :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (evalChain (realCupCochain a b)).comp (pushChain f 2))
      fun σ => by
        simp only [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain]
        rfl) c

/-- A cochain that is zero on the simplices in a set vanishes on the chains there. -/
theorem evalChain_eq_zero_of_null {n : ℕ} {S : Set X} {a : SingularSimplex X n → ℝ}
    (ha : ∀ σ : SingularSimplex X n, range σ ⊆ S → a σ = 0) {c : singularChains X n}
    (hc : c ∈ chainsWithin S n) : evalChain a c = 0 :=
  chainsOf_le (H := (evalChain a).ker) (fun σ hσ ↦ by
    simpa [AddMonoidHom.mem_ker] using ha σ hσ) hc

/-- The cup product of the coboundary of a function of points with a cocycle is read on the
boundary. -/
theorem evalChain_cup_coboundary {f : SingularSimplex X 0 → ℝ} {a b : SingularSimplex X 1 → ℝ}
    (ha : ∀ σ, a σ = f (σ.vertex 1) - f (σ.vertex 0)) (hb : IsRealOneCocycle b)
    (c : singularChains X 2) :
    evalChain (realCupCochain a b) c =
      evalChain (fun σ : SingularSimplex X 1 ↦ f (σ.vertex 0) * b σ) (singularBoundary X 1 c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (g := (evalChain fun σ : SingularSimplex X 1 ↦ f (σ.vertex 0) * b σ).comp
      (singularBoundary X 1)) fun σ ↦ ?_) c
  simp only [AddMonoidHom.comp_apply, σ.singularBoundary_eq_edge, map_add, map_sub,
    evalChain_toChain, realCupCochain, ha, SingularSimplex.face_two_eq_edge,
    SingularSimplex.face_zero_eq_edge, SingularSimplex.vertex_edge, Matrix.cons_val_zero,
    Matrix.cons_val_one, hb σ]
  ring

/-- The cup product on a chain with boundary in a set depends only on the two classes, for
representatives of which two are zero on the simplices in the set. -/
theorem evalChain_cup_congr_of_null {S : Set X} {c : singularChains X 2}
    (hc : singularBoundary X 1 c ∈ chainsWithin S 1) {u v : RealFirstCohomology X}
    {a a' b b' : SingularSimplex X 1 → ℝ}
    (ha : u.IsRepresentedBy a) (ha' : u.IsRepresentedBy a') (hb : v.IsRepresentedBy b)
    (hb' : v.IsRepresentedBy b') (na' : ∀ σ : SingularSimplex X 1, range σ ⊆ S → a' σ = 0)
    (nb : ∀ σ : SingularSimplex X 1, range σ ⊆ S → b σ = 0) :
    evalChain (realCupCochain a b) c = evalChain (realCupCochain a' b') c := by
  have key : ∀ {w : RealFirstCohomology X} {p q : SingularSimplex X 1 → ℝ},
      w.IsRepresentedBy p → w.IsRepresentedBy q → ∃ f : SingularSimplex X 0 → ℝ,
        ∀ σ : SingularSimplex X 1, p σ - q σ = f (σ.vertex 1) - f (σ.vertex 0) :=
    fun {w p q} hp hq ↦ exists_eq_sub_vertex (a := fun σ ↦ p σ - q σ) fun z hz ↦ by
      rw [show evalChain (fun σ ↦ p σ - q σ) = evalChain p - evalChain q from
        singularChains_addHom_ext fun σ ↦ by simp, AddMonoidHom.sub_apply, hp ⟨z, hz⟩,
        hq ⟨z, hz⟩, sub_self]
  obtain ⟨f, hf⟩ := key ha ha'
  obtain ⟨g, hg⟩ := key hb hb'
  have hbc : IsRealOneCocycle b := isRealOneCocycle_of_cycleClass hb
  have hac : IsRealOneCocycle a' := isRealOneCocycle_of_cycleClass ha'
  have e : evalChain (realCupCochain a b) = evalChain (realCupCochain a' b') +
      (evalChain fun σ : SingularSimplex X 1 => f (σ.vertex 0) * b σ).comp
        (singularBoundary X 1) -
      (evalChain fun σ : SingularSimplex X 1 => a' σ * g (σ.vertex 1)).comp
        (singularBoundary X 1) := by
    refine singularChains_addHom_ext fun σ => ?_
    have h1 := hf (σ.edge 0 1)
    have h2 := hg (σ.edge 1 2)
    simp only [SingularSimplex.vertex_edge, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      σ.singularBoundary_eq_edge, map_add, map_sub, evalChain_toChain, realCupCochain,
      SingularSimplex.face_two_eq_edge, SingularSimplex.face_zero_eq_edge,
      SingularSimplex.vertex_edge, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hbc σ, hac σ]
    linear_combination b (σ.edge 1 2) * h1 + a' (σ.edge 0 1) * h2
  rw [e, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, evalChain_eq_zero_of_null (fun σ hσ ↦ by simp [nb σ hσ]) hc,
    evalChain_eq_zero_of_null (fun σ hσ ↦ by simp [na' σ hσ]) hc, add_zero, sub_zero]

end Canon

end

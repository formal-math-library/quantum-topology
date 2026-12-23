import Canon.Skein.Surface.Triangulation.Ideal.Bordered
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Surface.CutExamples
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Skein.AnnulusStandard
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tests for punctured surfaces with boundary

The torus with one puncture, the sphere with three punctures and the disc with a puncture at the
centre and one on the boundary circle are punctured surfaces with boundary. The sphere with one
or two punctures, the monogon and the bigon are not, as they have `2 χ(S) ≥ d`. A punctured torus is
not compact; the monogon and the punctured annulus keep boundary.
-/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace PuncturedBorderedSurface.Sanity

open Surface

/-- The punctured surface underlying a punctured surface with boundary. -/
def underlying {E H F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I 1 F]
    (S : PuncturedBorderedSurface I F) : PuncturedSurface I F where
  punctures := S.punctures
  meets_boundary := S.meets_boundary
  finrank_eq := S.finrank_eq
  compactSpace := S.compactSpace
  t2Space := S.t2Space

/-- The type of a compact surface determines the genus and the number of boundary circles. -/
theorem type_unique {F : Type*} [TopologicalSpace F] {g n g' n' : ℕ}
    (h : IsOfType F g n 0) (h' : IsOfType F g' n' 0) : g = g' ∧ n = n' :=
  ⟨h.genus_unique h', h.boundaryCount_unique h'⟩

/-- A set covered by `k` preconnected subsets has at most `k` connected components, in finite
number. -/
theorem card_connectedComponents_le {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    (C : Fin k → Set X) (hC : ∀ i, IsPreconnected (C i)) (hne : ∀ i, (C i).Nonempty)
    (hsub : ∀ i, C i ⊆ S) (hcov : S ⊆ ⋃ i, C i) :
    Finite (ConnectedComponents S) ∧ Nat.card (ConnectedComponents S) ≤ k := by
  choose p hp using hne
  let f : Fin k → ConnectedComponents S :=
    fun i => ConnectedComponents.mk ⟨p i, hsub i (hp i)⟩
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov x.2)
    refine ⟨i, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have h : IsPreconnected (Subtype.val ⁻¹' C i : Set S) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hsub i)]
      exact hC i
    exact h.subset_connectedComponent (x := x) hi (show p i ∈ C i from hp i)
  have : Finite (ConnectedComponents S) := Finite.of_surjective f hf
  exact ⟨this, (Nat.card_le_card_of_surjective f hf).trans (by simp)⟩

/-! ### The torus with one puncture -/

/-- The torus with one puncture is a punctured surface with boundary. -/
theorem exists_torus (x : TorusOverHalfSpace) :
    ∃ S : PuncturedBorderedSurface (𝓡∂ 2) TorusOverHalfSpace, S.punctures = {x} := by
  have hb := TorusOverHalfSpace.boundary_eq_empty
  refine ⟨{
    punctures := {x}
    punctures_nonempty := Finset.singleton_nonempty x
    meets_boundary := fun y hy => absurd (hb ▸ hy) (notMem_empty y)
    finrank_eq := finrank_euclideanSpace_fin
    compactSpace := inferInstance
    t2Space := inferInstance
    connectedSpace := inferInstance
    orientation := TorusOverHalfSpace.orientation
    euler_lt := ?_ }, rfl⟩
  intro g b h
  obtain ⟨rfl, rfl⟩ := type_unique h
    (isOfType_torus.of_homeomorph TorusOverHalfSpace.ofProd.toHomeomorph)
  simp [hb]
  omega

/-- The underlying punctured surface of a punctured surface with boundary has the same punctures. -/
theorem underlying_punctures
    (S : PuncturedBorderedSurface (𝓡∂ 2) TorusOverHalfSpace) :
    (underlying S).punctures = S.punctures :=
  rfl

/-! ### Spheres -/

/-- The two-sphere, charted over the half-plane. -/
abbrev Sphere : Type := OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem isOfType_sphere : IsOfType Sphere 0 0 0 :=
  isOfType_of_homeomorph_standard
    ((OverHalfSpace.diffeomorph 2 _ ∞).toHomeomorph.symm.trans
      (Homeomorph.setCongr standard_zero_eq_sphere.symm))

/-- The sphere with finitely many punctures is a punctured surface with boundary exactly when
there are at least three of them. -/
theorem exists_sphere_iff (P : Finset Sphere) :
    (∃ S : PuncturedBorderedSurface (𝓡∂ 2) Sphere, S.punctures = P) ↔ 3 ≤ P.card := by
  have hb : (𝓡∂ 2).boundary Sphere = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  constructor
  · rintro ⟨S, rfl⟩
    have h := S.euler_lt 0 0 isOfType_sphere
    rw [hb, empty_sdiff, sdiff_empty] at h
    have h0 : Nat.card (ConnectedComponents ↥(∅ : Set Sphere)) = 0 :=
      Nat.card_eq_zero.2 (Or.inl ⟨fun c => by
        obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
        exact x.2⟩)
    rw [h0] at h
    simp at h
    omega
  · intro hP
    refine ⟨{
      punctures := P
      punctures_nonempty := Finset.card_pos.1 (by omega)
      meets_boundary := fun y hy => absurd (hb ▸ hy) (notMem_empty y)
      finrank_eq := finrank_euclideanSpace_fin
      compactSpace := inferInstance
      t2Space := inferInstance
      connectedSpace := ?_
      orientation := OverHalfSpace.orientation 2 (sphereOrientation 2)
      euler_lt := ?_ }, rfl⟩
    · have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isConnected_iff_connectedSpace.1
          (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
      exact inferInstanceAs (ConnectedSpace Sphere)
    · intro g b h
      obtain ⟨rfl, rfl⟩ := type_unique h isOfType_sphere
      rw [hb, empty_sdiff, sdiff_empty]
      simp
      omega

/-! ### The annulus -/

/-- A punctured surface with boundary on the annulus has a puncture on its boundary: punctures
in the interior alone do not suffice. -/
theorem exists_boundary_puncture_annulus
    (S : PuncturedBorderedSurface (𝓡∂ 2) CutExamples.Annulus) :
    ∃ p ∈ S.punctures, p ∈ (𝓡∂ 2).boundary CutExamples.Annulus := by
  have h0 : CutExamples.annulusPoint ∈ (𝓡∂ 2).boundary CutExamples.Annulus := by
    rw [EuclideanProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    exact ⟨((1 : Circle), ⊥), ⟨mem_univ _, Or.inl rfl⟩, rfl⟩
  obtain ⟨p, hp, hc⟩ := S.meets_boundary _ h0
  exact ⟨p, hp, connectedComponentIn_subset _ _ hc⟩

/-! ### The punctured surface is open -/

/-- A connected surface without a finite non-empty set of its points is not compact. -/
theorem not_isCompact_compl_finset {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F] [ConnectedSpace F] (P : Finset F)
    (hP : P.Nonempty) : ¬ IsCompact ((P : Set F)ᶜ) := by
  intro hc
  have hclopen : IsClopen (P : Set F) :=
    ⟨P.finite_toSet.isClosed, isClosed_compl_iff.1 hc.isClosed⟩
  have huniv : (P : Set F) = univ := hclopen.eq_univ (Finset.coe_nonempty.2 hP)
  have : Finite F := finite_univ_iff.1 (huniv ▸ P.finite_toSet)
  obtain ⟨x, -⟩ := hP
  let e := chartAt (EuclideanHalfSpace 2) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have ho : IsOpen (e '' {x}) :=
    e.isOpen_image_of_subset_source (isOpen_discrete _) (singleton_subset_iff.2 hx)
  rw [image_singleton] at ho
  have hconn : PreconnectedSpace (EuclideanHalfSpace 2) :=
    Subtype.preconnectedSpace (convex_halfSpace_ge
      ⟨fun a b => rfl, fun a b => rfl⟩ (0 : ℝ)).isPreconnected
  have : T1Space (EuclideanHalfSpace 2) := Subtype.t1Space
  have hH := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty _)
  have h0 : (⟨0, by simp⟩ : EuclideanHalfSpace 2) ∈ ({e x} : Set _) := hH ▸ mem_univ _
  have h1 : (⟨EuclideanSpace.single 0 1, by simp⟩ : EuclideanHalfSpace 2) ∈
      ({e x} : Set _) := hH ▸ mem_univ _
  have := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) (h0.trans h1.symm)
  simp at this

/-- The surface without its punctures is never compact. -/
theorem not_isCompact_compl_punctures {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) 1 F]
    (S : PuncturedBorderedSurface (𝓡∂ 2) F) : ¬ IsCompact ((S.punctures : Set F)ᶜ) :=
  have := S.t2Space
  have := S.connectedSpace
  not_isCompact_compl_finset S.punctures S.punctures_nonempty

/-! ### The disc -/

/-- The point of the boundary circle at angle `θ`. -/
def circlePoint (θ : ℝ) : ClosedBall 2 :=
  ClosedBall.mk !₂[Real.cos θ, Real.sin θ] (le_of_eq (by simp [EuclideanSpace.norm_eq]))

theorem continuous_circlePoint : Continuous circlePoint :=
  ClosedBall.isEmbedding_val.isInducing.continuous_iff.2
    (show Continuous fun θ : ℝ => (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) by
      fun_prop)

theorem circlePoint_mem (θ : ℝ) : circlePoint θ ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
  simp [ClosedBall.boundary_eq, circlePoint, EuclideanSpace.norm_eq]

theorem exists_circlePoint {x : ClosedBall 2} (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2)) :
    ∃ θ ∈ Ioc (-Real.pi) Real.pi, circlePoint θ = x := by
  rw [ClosedBall.boundary_eq] at hx
  have hx' : ‖x.val‖ = 1 := hx
  let z : ℂ := ⟨x.val 0, x.val 1⟩
  have hz : ‖z‖ = 1 := by
    rw [← hx', EuclideanSpace.norm_eq]
    simp [z, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_two]
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  refine ⟨z.arg, Complex.arg_mem_Ioc z, ClosedBall.ext ?_⟩
  ext i
  fin_cases i
  · simp [circlePoint, Complex.cos_arg hz0, hz, z]
  · simp [circlePoint, Complex.sin_arg, hz, z]

theorem circlePoint_injOn : InjOn circlePoint (Ioc (-Real.pi) Real.pi) := by
  intro a ha b hb h
  have hc := congrArg (fun x : ClosedBall 2 => x.val 0) h
  have hs := congrArg (fun x : ClosedBall 2 => x.val 1) h
  simp [circlePoint] at hc hs
  have he : Real.Angle.cos (a : Real.Angle) = Real.Angle.cos b ∧
      Real.Angle.sin (a : Real.Angle) = Real.Angle.sin b := by simp [hc, hs]
  have := congrArg Real.Angle.toReal (Real.Angle.cos_sin_inj he.1 he.2)
  rwa [Real.Angle.toReal_coe_eq_self_iff.2 ha, Real.Angle.toReal_coe_eq_self_iff.2 hb] at this

theorem isOfType_disc : IsOfType (ClosedBall 2) 0 1 0 :=
  isOfType_closedBall_euclidean

/-- The boundary circle without the point at angle `π` has one component. -/
theorem card_boundary_diff_one :
    Nat.card (ConnectedComponents
      ↥((𝓡∂ 2).boundary (ClosedBall 2) \ {circlePoint Real.pi})) = 1 := by
  have hp := Real.pi_pos
  have h0 : circlePoint 0 ∈ (𝓡∂ 2).boundary (ClosedBall 2) \ {circlePoint Real.pi} :=
    ⟨circlePoint_mem 0, fun h => hp.ne
      (circlePoint_injOn ⟨neg_lt_zero.2 hp, hp.le⟩ ⟨by linarith, le_rfl⟩ h)⟩
  obtain ⟨hfin, hle⟩ := card_connectedComponents_le
    (S := (𝓡∂ 2).boundary (ClosedBall 2) \ {circlePoint Real.pi})
    (fun _ : Fin 1 => circlePoint '' Ioo (-Real.pi) Real.pi)
    (fun _ => isPreconnected_Ioo.image _ continuous_circlePoint.continuousOn)
    (fun _ => (nonempty_Ioo.2 (by linarith)).image _)
    (fun _ => by
      rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨circlePoint_mem θ, fun h => hθ.2.ne
        (circlePoint_injOn ⟨hθ.1, hθ.2.le⟩ ⟨by linarith, le_rfl⟩ h)⟩)
    (by
      rintro x ⟨hx, hne⟩
      obtain ⟨θ, hθ, rfl⟩ := exists_circlePoint hx
      exact mem_iUnion.2
        ⟨0, θ, ⟨hθ.1, lt_of_le_of_ne hθ.2 fun h => hne (by rw [h]; rfl)⟩, rfl⟩)
  have : Nonempty (ConnectedComponents
      ↥((𝓡∂ 2).boundary (ClosedBall 2) \ {circlePoint Real.pi})) :=
    ⟨ConnectedComponents.mk ⟨_, h0⟩⟩
  have := Nat.card_pos (α := ConnectedComponents
    ↥((𝓡∂ 2).boundary (ClosedBall 2) \ {circlePoint Real.pi}))
  omega

/-- The monogon, a disc with one puncture on its boundary circle, is not a punctured surface
with boundary: `2 χ = 2` and `d = 1`. -/
theorem not_exists_monogon :
    ¬ ∃ S : PuncturedBorderedSurface (𝓡∂ 2) (ClosedBall 2),
      S.punctures = {circlePoint Real.pi} := by
  rintro ⟨S, hS⟩
  have h := S.euler_lt 0 1 isOfType_disc
  rw [hS, Finset.coe_singleton, card_boundary_diff_one] at h
  have he : ({circlePoint Real.pi} : Set (ClosedBall 2)) \ (𝓡∂ 2).boundary (ClosedBall 2) = ∅ :=
    sdiff_eq_empty.2 (singleton_subset_iff.2 (circlePoint_mem _))
  rw [he] at h
  simp at h

/-- The bigon, a disc with two punctures on its boundary circle, is not a punctured surface with
boundary: `2 χ = 2` and `d = 2`. -/
theorem not_exists_bigon :
    ¬ ∃ S : PuncturedBorderedSurface (𝓡∂ 2) (ClosedBall 2),
      (S.punctures : Set (ClosedBall 2)) = {circlePoint 0, circlePoint Real.pi} := by
  rintro ⟨S, hS⟩
  have hp := Real.pi_pos
  have h := S.euler_lt 0 1 isOfType_disc
  obtain ⟨-, hle⟩ := card_connectedComponents_le
    (S := (𝓡∂ 2).boundary (ClosedBall 2) \ {circlePoint 0, circlePoint Real.pi})
    (fun i : Fin 2 => circlePoint '' (![Ioo (-Real.pi) 0, Ioo 0 Real.pi] i))
    (fun i => by
      refine IsPreconnected.image ?_ _ continuous_circlePoint.continuousOn
      fin_cases i <;> exact isPreconnected_Ioo)
    (fun i => by
      refine Set.Nonempty.image _ ?_
      fin_cases i <;> simp [hp])
    (fun i => by
      rintro _ ⟨θ, hθ, rfl⟩
      have hθ' : θ ∈ Ioo (-Real.pi) Real.pi ∧ θ ≠ 0 := by
        fin_cases i
        · exact ⟨⟨hθ.1, hθ.2.trans hp⟩, hθ.2.ne⟩
        · exact ⟨⟨(neg_lt_zero.2 hp).trans hθ.1, hθ.2⟩, hθ.1.ne'⟩
      refine ⟨circlePoint_mem θ, ?_⟩
      rintro (h | h)
      · exact hθ'.2 (circlePoint_injOn ⟨hθ'.1.1, hθ'.1.2.le⟩ ⟨neg_lt_zero.2 hp, hp.le⟩ h)
      · exact hθ'.1.2.ne (circlePoint_injOn ⟨hθ'.1.1, hθ'.1.2.le⟩ ⟨by linarith, le_rfl⟩ h))
    (by
      rintro x ⟨hx, hne⟩
      obtain ⟨θ, hθ, rfl⟩ := exists_circlePoint hx
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      rcases lt_trichotomy θ 0 with h | h | h
      · exact mem_iUnion.2 ⟨0, θ, ⟨hθ.1, h⟩, rfl⟩
      · exact absurd (by rw [h]) hne.1
      · exact mem_iUnion.2
          ⟨1, θ, ⟨h, lt_of_le_of_ne hθ.2 fun e => hne.2 (by rw [e])⟩, rfl⟩)
  have he : ({circlePoint 0, circlePoint Real.pi} : Set (ClosedBall 2)) \
      (𝓡∂ 2).boundary (ClosedBall 2) = ∅ :=
    sdiff_eq_empty.2 (insert_subset_iff.2
      ⟨circlePoint_mem _, singleton_subset_iff.2 (circlePoint_mem _)⟩)
  rw [hS, he] at h
  simp at h
  omega

/-- The disc with a puncture at its centre and one on its boundary circle is a punctured surface
with boundary: `χ = 0` and `d = 1`. -/
theorem exists_puncturedMonogon :
    ∃ S : PuncturedBorderedSurface (𝓡∂ 2) (ClosedBall 2),
      (S.punctures : Set (ClosedBall 2)) =
        {ClosedBall.mk 0 (by simp), circlePoint Real.pi} := by
  classical
  have hbd : (ClosedBall.mk 0 (by simp) : ClosedBall 2) ∉ (𝓡∂ 2).boundary (ClosedBall 2) := by
    simp [ClosedBall.boundary_eq]
  refine ⟨{
    punctures := {ClosedBall.mk 0 (by simp), circlePoint Real.pi}
    punctures_nonempty := Finset.insert_nonempty _ _
    meets_boundary := ?_
    finrank_eq := finrank_euclideanSpace_fin
    compactSpace := inferInstance
    t2Space := inferInstance
    connectedSpace := inferInstance
    orientation := ClosedBall.orientation 2
    euler_lt := ?_ }, by simp⟩
  · intro x hx
    refine ⟨circlePoint Real.pi, by simp, ?_⟩
    have hconn : IsPreconnected ((𝓡∂ 2).boundary (ClosedBall 2)) := by
      have himg : circlePoint '' univ = (𝓡∂ 2).boundary (ClosedBall 2) := by
        ext y
        refine ⟨?_, fun hy => ?_⟩
        · rintro ⟨θ, -, rfl⟩
          exact circlePoint_mem θ
        · obtain ⟨θ, -, rfl⟩ := exists_circlePoint hy
          exact ⟨θ, mem_univ _, rfl⟩
      exact himg ▸ isPreconnected_univ.image _ continuous_circlePoint.continuousOn
    rw [hconn.connectedComponentIn hx]
    exact circlePoint_mem _
  · intro g b h
    obtain ⟨rfl, rfl⟩ := type_unique h isOfType_disc
    have e1 : (({ClosedBall.mk 0 (by simp), circlePoint Real.pi} : Finset (ClosedBall 2)) :
        Set (ClosedBall 2)) \ (𝓡∂ 2).boundary (ClosedBall 2) = {ClosedBall.mk 0 (by simp)} := by
      ext y
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_sdiff, mem_insert_iff,
        mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hy⟩
        · rfl
        · exact absurd (circlePoint_mem _) hy
      · rintro rfl
        exact ⟨Or.inl rfl, hbd⟩
    have e2 : (𝓡∂ 2).boundary (ClosedBall 2) \
        (({ClosedBall.mk 0 (by simp), circlePoint Real.pi} : Finset (ClosedBall 2)) :
          Set (ClosedBall 2)) = (𝓡∂ 2).boundary (ClosedBall 2) \ {circlePoint Real.pi} := by
      ext y
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_sdiff, mem_insert_iff,
        mem_singleton_iff, not_or]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hbd (e ▸ h.1), h.2⟩⟩
    rw [e1, e2, card_boundary_diff_one]
    simp

/-! ### The carrier -/

/-- The torus with its punctures removed is not compact. -/
theorem not_isCompact_carrier :
    ∀ S : PuncturedSurface (𝓡∂ 2) TorusOverHalfSpace,
      S.punctures.Nonempty → ¬ IsCompact S.carrier :=
  fun S hS => not_isCompact_compl_finset S.punctures hS

/-- The punctured surface is open in the compact surface. -/
theorem isOpen_carrier {E H F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F]
    (S : PuncturedSurface I F) : IsOpen S.carrier := by
  have := S.t2Space
  exact S.punctures.finite_toSet.isClosed.isOpen_compl

/-- The monogon keeps its boundary, an open interval: one component. -/
theorem card_boundary_carrier_monogon :
    ∀ S : PuncturedSurface (𝓡∂ 2) (ClosedBall 2),
      (S.punctures : Set (ClosedBall 2)) = {circlePoint Real.pi} →
        Nat.card (ConnectedComponents ↥((𝓡∂ 2).boundary (ClosedBall 2) ∩ S.carrier)) = 1 := by
  intro S hS
  rw [PuncturedSurface.carrier, hS, ← sdiff_eq]
  exact card_boundary_diff_one

/-- The monogon is a punctured surface: one puncture on the circle meets its only component. -/
theorem exists_monogon :
    ∃ S : PuncturedSurface (𝓡∂ 2) (ClosedBall 2),
      (S.punctures : Set (ClosedBall 2)) = {circlePoint Real.pi} := by
  obtain ⟨S, hS⟩ := exists_puncturedMonogon
  refine ⟨{
    punctures := {circlePoint Real.pi}
    meets_boundary := fun x hx => ?_
    finrank_eq := S.finrank_eq
    compactSpace := S.compactSpace
    t2Space := S.t2Space }, by simp⟩
  obtain ⟨p, hp, hc⟩ := S.meets_boundary x hx
  have hp' : p ∈ (S.punctures : Set (ClosedBall 2)) := hp
  rw [hS] at hp'
  rcases hp' with h | h
  · exact absurd (h ▸ connectedComponentIn_subset _ _ hc) (by simp [ClosedBall.boundary_eq])
  · exact ⟨p, by simpa using h, hc⟩

/-- The annulus keeps boundary: the boundary is infinite and only finitely many of its points
are removed. -/
theorem boundary_carrier_annulus :
    ∀ S : PuncturedSurface (𝓡∂ 2) CutExamples.Annulus,
      ((𝓡∂ 2).boundary CutExamples.Annulus ∩ S.carrier).Nonempty := by
  intro S
  have := (Ioc_infinite (neg_lt_self Real.pi_pos)).to_subtype
  have : Infinite Circle := Infinite.of_injective
    (fun x : Ioc (-Real.pi) Real.pi => Circle.exp x) (fun a b h => Subtype.ext (by
      have := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
      rwa [Circle.arg_exp a.2.1 a.2.2, Circle.arg_exp b.2.1 b.2.2] at this))
  let j : Circle → CutExamples.Annulus :=
    fun z => Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ (z, ⊥)
  have hj : ∀ z, j z ∈ (𝓡∂ 2).boundary CutExamples.Annulus := fun z => by
    rw [EuclideanProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    exact ⟨(z, ⊥), ⟨mem_univ _, Or.inl rfl⟩, rfl⟩
  have hinj : Function.Injective j := fun a b h =>
    congrArg Prod.fst ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective h)
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
    (Set.infinite_range_of_injective hinj).exists_notMem_finset S.punctures
  exact ⟨j z, hj z, hz⟩

end PuncturedBorderedSurface.Sanity

end

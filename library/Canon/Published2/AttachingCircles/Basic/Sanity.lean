/-
Tests for attaching circles and the moves between them.
-/
import Canon.FloerAnalysis.Moves.Sanity
import Canon.Lemmas.Links2.AttachingCircles.Criteria
import Canon.Lemmas.Manifold.KinkedSphere
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Published2.AttachingCircles.Basic

/-!
# Tests for attaching circles

Both families of circles of a pointed Heegaard diagram are sets of attaching circles.  Their number
is fixed by the genus and by the number of basepoints, their classes span a subgroup of rank `g` of
the first homology, and none of them bounds a disc if there is one basepoint.  On the torus the
meridian is a set of attaching circles, but no family without circles is.  On the sphere no circle
is one, as it cuts the sphere into two discs; with a basepoint in each of the discs it is one again.
The family without circles is one there, unless one more chart makes the sphere not smooth.
A circle of the plane that surrounds the origin is not joined to one that does not, if the moves
have to avoid the origin.
-/

namespace Published2.AttachingCircles.Sanity

open Set Topology FloerAnalysis
open scoped Manifold ContDiff

section Systems

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {γ γ' : Fin n → Circle → S}

/-- Every circle has to keep off the avoided set. -/
theorem not_isCircleSystem_univ (i : Fin n) : ¬ IsCircleSystem univ γ := fun h =>
  disjoint_left.1 (h.2.2 i) (mem_range_self 1) trivial

/-- A circle taken twice is no system. -/
theorem not_isCircleSystem_twice (c : Circle → S) : ¬ IsCircleSystem ∅ fun _ : Fin 2 => c :=
  fun h => disjoint_left.1 (h.2.1 (i := 0) (j := 1) (by decide)) (mem_range_self 1)
    (mem_range_self 1)

/-- A move leads back as well. -/
theorem isMove_symm {avoid : Set S} (h : IsMove avoid γ γ') : IsMove avoid γ' γ :=
  h.imp (fun h => by
    obtain ⟨F, hF, h0, h1, ht⟩ := h
    refine ⟨fun i p => F i (1 - p.1, p.2), fun i => (hF i).comp ?_, by simpa using h1,
      by simpa using h0, fun t ht' => ?_⟩
    · exact ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    · exact ht (1 - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩) IsSmoothHandleslide.symm

end Systems

section Surfaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g n k : ℕ} {w : Fin k → S}
  {γ : Fin n → Circle → S}

/-- With one basepoint, attaching circles are the same by either definition, if they have to keep
off the basepoint. -/
theorem isPointedSet_one_iff [RiemannSurface S] {z : S} :
    IsPointedSet (fun _ : Fin 1 => z) γ ↔ IsAttachingSet γ ∧ ∀ i, z ∉ range (γ i) := by
  rw [isPointedSet_iff, isAttachingSet_iff, range_const]
  constructor
  · rintro ⟨⟨g, hS, hn⟩, h, hp⟩
    have hz : ∀ i, z ∉ range (γ i) := fun i hi => disjoint_left.1 (h.2.2 i) hi rfl
    refine ⟨⟨Nat.add_right_cancel hn ▸ hS, ⟨h.1, h.2.1, fun _ => disjoint_empty _⟩,
      ⟨z, by simpa using hz⟩, isPreconnected_of_forall z fun p hp' => ?_⟩, hz⟩
    obtain ⟨-, hm, -⟩ := hp p hp'
    exact ⟨_, connectedComponentIn_subset _ _, hm, mem_connectedComponentIn hp',
      isPreconnected_connectedComponentIn⟩
  · rintro ⟨⟨hS, h, hc⟩, hz⟩
    refine ⟨⟨n, hS, rfl⟩, ⟨h.1, h.2.1, fun i => disjoint_singleton_right.2 (hz i)⟩,
      fun p hp => ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩⟩
    exact hc.isPreconnected.subset_connectedComponentIn hp subset_rfl (by simpa using hz)

/-- The lower circles of a pointed Heegaard diagram are a set of attaching circles. -/
theorem isPointedSet_lower (D : PointedDiagram) : IsPointedSet D.w D.lower :=
  (isPointedSet_diagram D).1

/-- The upper circles of a pointed Heegaard diagram are a set of attaching circles. -/
theorem isPointedSet_upper (D : PointedDiagram) : IsPointedSet D.w D.upper :=
  (isPointedSet_diagram D).2

/-- The classes of the circles span a subgroup of rank `g` on a surface of genus `g`. -/
theorem finrank_homologyClass (hS : Surface.IsOfType S g 0 0) (h : IsPointedSet w γ) :
    (range h.isCircleSystem.homologyClass).finrank ℤ = g := by
  have := h.two_mul_finrank
  rw [Links.AttachingCircles.finrank_homology hS] at this
  omega

/-- On a surface of genus `g` with `k` basepoints there are `g + k - 1` circles. -/
theorem card_add_one (hS : Surface.IsOfType S g 0 0) (h : IsPointedSet w γ) : n + 1 = g + k := by
  obtain ⟨g', hS', hn⟩ := h.exists_isOfType
  have h1 := Links.AttachingCircles.finrank_homology hS
  have h2 := Links.AttachingCircles.finrank_homology hS'
  omega

/-- On a surface of positive genus the family without circles is no set of attaching circles, even
if there is one basepoint only. -/
theorem not_isPointedSet_elim0 (hS : Surface.IsOfType S (g + 1) 0 0) (z : S) :
    ¬ IsPointedSet (fun _ : Fin 1 => z) (Fin.elim0 : Fin 0 → Circle → S) := fun h => by
  have := card_add_one hS h
  omega

/-- There are as many attaching circles as the genus of the surface says. -/
theorem card_eq_genus (hS : Surface.IsOfType S g 0 0) (h : IsAttachingSet γ) : n = g := by
  have h1 := Links.AttachingCircles.finrank_homology hS
  have h2 := Links.AttachingCircles.finrank_homology h.isOfType
  omega

/-- An attaching circle does not bound a disc in the surface. -/
theorem not_isAttachingSet_of_nullhomotopic {c : C(Circle, S)} (hc : c.Nullhomotopic) {i : Fin n}
    (hi : γ i = c) : ¬ IsAttachingSet γ := fun h => by
  refine h.linearIndependent.ne_zero i ((congrArg _ (ContinuousMap.ext (congrFun hi))).trans ?_)
  exact Published2.Homology.curveClass_eq_zero hc

end Surfaces

/-- On the torus the meridian is a set of attaching circles. -/
theorem isAttachingSet_torus : IsAttachingSet CliffordDiagram.diagram.lower := by
  refine (isPointedSet_one_iff (z := CliffordDiagram.diagram.w 0)).1 ?_ |>.1
  convert isPointedSet_lower CliffordDiagram.diagram

section Kink

attribute [local instance] KinkedSphere.chartedSpace

/-- The surface has to be smooth: on the sphere with a chart that has a kink the family without
circles is no set of attaching circles. -/
theorem not_isAttachingSet_kinkedSphere :
    ¬ IsAttachingSet (Fin.elim0 : Fin 0 → Circle → OnePoint ℂ) := fun h =>
  KinkedSphere.not_isManifold h.isManifold

end Kink

section Sphere

open Canon.Models.RiemannSphereOnePoint PlaneCircles SphereDiagrams

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A circle of the plane is a smooth circle on the sphere. -/
theorem isCircleSystem_planeCircle (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsCircleSystem ∅ fun _ : Fin 1 => planeCircle c r :=
  ⟨fun _ => isSmoothEmbedding_planeCircle c hr.ne',
    fun i j h => absurd (Subsingleton.elim i j) h, fun _ => disjoint_empty _⟩

/-- On the sphere it is no set of attaching circles: it cuts the sphere into two discs. -/
theorem not_isAttachingSet_planeCircle {c : ℂ} {r : ℝ} (hr : 0 < r) :
    ¬ IsAttachingSet fun _ : Fin 1 => planeCircle c r := by
  intro h
  obtain ⟨-, -, ⟨x, hx⟩, h⟩ := isAttachingSet_iff.1 h
  obtain ⟨m, -, hm⟩ := existsUnique_component_one hr (w₀ := c) (w₁ := c + (2 * r : ℝ))
    (Or.inl ⟨by simpa, by simp [abs_of_pos hr]; linarith⟩) x hx
  have hall : ∀ m : Fin 2, ((![c, c + (2 * r : ℝ)] m : ℂ) : OnePoint ℂ) ∈
      connectedComponentIn (⋃ i : Fin 1, range ((fun _ => planeCircle c r) i))ᶜ x := fun m => by
    refine h.subset_connectedComponentIn hx subset_rfl ?_
    rw [iUnion_one, mem_compl_iff, coe_mem_range_planeCircle hr]
    fin_cases m
    · simpa using hr.ne
    · simp [abs_of_pos hr]
      linarith
  exact zero_ne_one ((hm 0 (hall 0)).trans (hm 1 (hall 1)).symm)

/-- On the sphere the family without circles is a set of attaching circles. -/
theorem isAttachingSet_sphere : IsAttachingSet (Fin.elim0 : Fin 0 → Circle → OnePoint ℂ) :=
  isAttachingSet_iff.2 ⟨Surface.isOfType_onePoint_complex,
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, by simpa using isConnected_univ⟩

/-- With a basepoint on either side a circle is a set of attaching circles. -/
theorem isPointedSet_planeCircle :
    IsPointedSet (fun m : Fin 2 => ((![0, 2] m : ℂ) : OnePoint ℂ))
      fun _ : Fin 1 => planeCircle 0 1 := by
  refine isPointedSet_iff.2 ⟨⟨0, Surface.isOfType_onePoint_complex, rfl⟩,
    ⟨(isCircleSystem_planeCircle 0 one_pos).1, (isCircleSystem_planeCircle 0 one_pos).2.1,
      fun _ => disjoint_right.2 ?_⟩, existsUnique_component_one one_pos (Or.inl (by simp))⟩
  rintro _ ⟨m, rfl⟩ h
  have := (coe_mem_range_planeCircle one_pos).1 h
  fin_cases m <;> simp at this

/-- No component may hold two basepoints. -/
theorem not_isPointedSet_sphere : ¬ IsPointedSet (fun m : Fin 2 => ((![0, 2] m : ℂ) : OnePoint ℂ))
    (Fin.elim0 : Fin 0 → Circle → OnePoint ℂ) := by
  intro h
  obtain ⟨m, -, hm⟩ := h.existsUnique_mem OnePoint.infty (by simp)
  have hall : ∀ m : Fin 2, ((![0, 2] m : ℂ) : OnePoint ℂ) ∈ connectedComponentIn
      (⋃ i, range ((Fin.elim0 : Fin 0 → Circle → OnePoint ℂ) i))ᶜ OnePoint.infty := fun m =>
    (by simpa using isPreconnected_univ :
      IsPreconnected (⋃ i, range ((Fin.elim0 : Fin 0 → Circle → OnePoint ℂ) i))ᶜ)
        |>.subset_connectedComponentIn (by simp) subset_rfl (by simp)
  exact zero_ne_one ((hm 0 (hall 0)).trans (hm 1 (hall 1)).symm)

/-! ### Moves -/

/-- Without points to avoid, a circle about `4` and a circle about `0` are joined. -/
theorem areJoined_shift :
    AreJoined ∅ (fun _ : Fin 1 => planeCircle 4 1) fun _ : Fin 1 => planeCircle 0 1 :=
  .single (Or.inl isSmoothCircleIsotopy_shift)

/-- If the moves avoid `0` and `∞`, they are not: a single circle moves by isotopies only, and the
number of times that it winds around `0` does not change, up to its sign. -/
theorem not_areJoined_shift :
    ¬ AreJoined ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ))
      (fun _ : Fin 1 => planeCircle 4 1) fun _ : Fin 1 => planeCircle 0 1 := by
  intro h
  have key : ∀ γ : Fin 1 → Circle → OnePoint ℂ,
      AreJoined ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ))
        (fun _ : Fin 1 => planeCircle 4 1) γ →
      ∃ (c : Circle → OnePoint ℂ) (D : C(Circle, Circle)), IsEmbedding c ∧
        range c = range (γ 0) ∧ (∀ u, D u = sphereDirection 0 (c u)) ∧ Circle.degree D = 0 := by
    intro γ hγ
    induction hγ with
    | refl =>
      obtain ⟨D, hD, hd⟩ := exists_degree_sphereDirection (a := 0) (c := 4) one_pos (by simp)
      exact ⟨_, D, isEmbedding_planeCircle 4 one_ne_zero, rfl, hD, hd⟩
    | @tail γ γ' _ hs ih =>
      obtain ⟨c, D, hc, hr, hD, hd⟩ := ih
      rcases hs with ⟨F, hF, h0, h1, ht⟩ | hs
      · have e0 : range (fun u => F 0 (0, u)) = range (γ 0) := by
          obtain ⟨i, hi⟩ := (h0 ▸ mem_range_self (0 : Fin 1) :
            range (fun u => F 0 (0, u)) ∈ range (range ∘ γ))
          rw [← hi, Subsingleton.elim i 0]
          rfl
        have e1 : range (fun u => F 0 (1, u)) = range (γ' 0) := by
          obtain ⟨i, hi⟩ := (h1 ▸ mem_range_self (0 : Fin 1) :
            range (fun u => F 0 (1, u)) ∈ range (range ∘ γ'))
          rw [← hi, Subsingleton.elim i 0]
          rfl
        have hφ : Continuous fun p : unitInterval × Circle =>
            sphereDirection 0 (F 0 ((p.1 : ℝ), p.2)) :=
          (continuousOn_sphereDirection 0).comp_continuous
            ((hF 0).continuous.comp (by fun_prop)) fun p => mem_compl_pair subset_rfl
              (disjoint_left.1 ((ht _ p.1.2).1 0).2 (mem_range_self p.2))
        let d : unitInterval → C(Circle, Circle) := fun t =>
          ⟨fun u => sphereDirection 0 (F 0 ((t : ℝ), u)), hφ.comp (Continuous.prodMk_right t)⟩
        have hhom : Circle.degree (d 0) = Circle.degree (d 1) :=
          Circle.degree_eq_of_homotopic ⟨⟨⟨_, hφ⟩, fun _ => rfl, fun _ => rfl⟩⟩
        obtain ⟨ε, hε⟩ := Manifold3.exists_unit_degree_of_range_eq
          ((ht 0 (by norm_num)).1 0).1.isEmbedding hc (e0.trans hr.symm) (φ := sphereDirection 0)
          (a := d 0) (fun _ => by simp [d]) hD
        exact ⟨_, d 1, ((ht 1 (by norm_num)).1 0).1.isEmbedding, e1, fun _ => by simp [d],
          by rw [← hhom, hε, hd, mul_zero]⟩
      · exact absurd hs.two_le (by norm_num)
  obtain ⟨c, D, hc, hr, hD, hd⟩ := key _ h
  obtain ⟨D', hD', hd'⟩ := exists_degree_sphereDirection_self (0 : ℂ) one_pos
  obtain ⟨ε, hε⟩ := Manifold3.exists_unit_degree_of_range_eq hc
    (isEmbedding_planeCircle 0 one_ne_zero) hr (φ := sphereDirection 0) (a := D) hD hD'
  rw [hd, hd', mul_one] at hε
  exact Units.ne_zero ε hε.symm

/-- Two circles about the origin, the smaller one of which shrinks. -/
theorem isSmoothCircleIsotopy_shrink :
    IsSmoothCircleIsotopy ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} :
      Set (OnePoint ℂ)) ![planeCircle 0 (1 / 4), planeCircle 0 3]
      ![planeCircle 0 (1 / 8), planeCircle 0 3] := by
  have hoff : ∀ r : ℝ, 0 < r → r ≠ 1 → Disjoint (range (planeCircle 0 r))
      ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)) := by
    refine fun r h0 h1 => disjoint_right.2 ?_
    rintro _ (rfl | rfl | rfl) h
    · exact h0.ne (by simpa using (coe_mem_range_planeCircle h0).1 h)
    · exact h1 (by simpa using ((coe_mem_range_planeCircle h0).1 h).symm)
    · exact infty_notMem_range_planeCircle _ _ h
  let F : Fin 2 → ℝ × Circle → OnePoint ℂ :=
    ![fun p => planeCircle 0 (1 / 4 - p.1 / 8) p.2, fun p => planeCircle 0 3 p.2]
  refine ⟨F, Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_, ?_, fun t ht => ?_⟩
  · exact contMDiff_movingCircle (c := fun _ => 0) (r := fun t => 1 / 4 - t / 8) contDiff_const
      (by fun_prop)
  · exact contMDiff_movingCircle (c := fun _ => 0) (r := fun _ => 3) contDiff_const contDiff_const
  · refine congrArg range (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩))
    simp [F]
  · refine congrArg range (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩))
    norm_num [F]
  · have h0 : (0 : ℝ) < 1 / 4 - t / 8 := by linarith [ht.2]
    have h1 : Disjoint (range fun u => F 0 (t, u)) (range fun u => F 1 (t, u)) :=
      disjoint_range_planeCircle h0 three_pos fun z h => by
        rw [h]
        linarith [ht.1]
    refine ⟨Fin.forall_fin_two.2 ⟨⟨isSmoothEmbedding_planeCircle 0 h0.ne', hoff _ h0 ?_⟩,
      isSmoothEmbedding_planeCircle 0 three_pos.ne', hoff _ three_pos (by norm_num)⟩,
      Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => h1⟩,
        Fin.forall_fin_two.2 ⟨fun _ => h1.symm, fun h => absurd rfl h⟩⟩⟩
    linarith [ht.1]

/-- A handleslide followed by an isotopy joins two pairs of circles. -/
theorem areJoined_slide : AreJoined ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
    OnePoint.infty} : Set (OnePoint ℂ)) slideLower ![planeCircle 0 (1 / 8), planeCircle 0 3] :=
  .trans (.single (Or.inr isSmoothHandleslide_sphere))
    (.single (Or.inl isSmoothCircleIsotopy_shrink))

end Sphere

end Published2.AttachingCircles.Sanity

/-
Tests of domains in multi-diagrams.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Links2.Domains.Endpoints
import Canon.Lemmas.Links2.Domains.Triangle
import Canon.Published2.Domains.Polygon

/-! With two families the domains of polygons are the domains from one generator to another one;
with three lines of the plane the triangle between them is one; without corners the domains are the
multi-periodic ones. -/

namespace Published2.PolygonDomainSanity

noncomputable section

open Set Complex

open FloerAnalysis (MultiDiagram curveUnion exists_straightening_crossing)

open HeegaardFloer Published2.Domains

/-- One set of a family and the others make up the whole family. -/
theorem union_others {X ι : Type*} (C : ι → Set X) (i : ι) :
    C i ∪ ⋃ j ∈ {j | j ≠ i}, C j = ⋃ j, C j := by
  refine (union_subset (subset_iUnion _ _) (iUnion₂_subset fun j _ => subset_iUnion _ j)).antisymm
    (iUnion_subset fun j => ?_)
  rcases eq_or_ne j i with rfl | e
  · exact subset_union_left
  · exact (subset_biUnion_of_mem (u := C) e).trans subset_union_right

/-- On the plane without curves the domains are the constant functions. -/
theorem isMultiDomain_empty_iff {f : ℂ → ℤ} :
    IsMultiDomain (fun _ : Fin 2 => (∅ : Set ℂ)) ∅ 0 f ↔ ∀ p q, f p = f q := by
  constructor
  · intro h p q
    refine h.1.2 q (by simp) p ?_
    rw [iUnion_const, compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  · exact fun h => ⟨⟨fun _ hp => (mem_iUnion.1 hp).elim fun _ => False.elim, fun _ _ _ _ => h _ _⟩,
      fun _ h => h.elim, fun i => ⟨fun _ _ => rfl, fun _ hp => hp.1.elim⟩⟩

/-! ### A triangle -/

/-- The boundary of the triangle between three lines of the plane: on every line it ends in the
first corner and starts in the next, clockwise. -/
theorem isMultiDomain_triangle_iff {w : Set ℂ} {c : Fin 3 → ℂ → ℤ} :
    IsMultiDomain triangleLine w c triangleDomain ↔ (∀ p ∈ w, triangleDomain p = 0) ∧ ∀ j p,
      c j p = (if p = triangleCorner j then 1 else 0) - if p =
        triangleCorner (j + 1) then 1 else 0 := by
  have h0 : IsTwoChain (⋃ j, triangleLine j) triangleDomain :=
    ⟨fun _ hp => triangleDomain_eq_zero hp, fun p hp q hq => triangleDomain_eq_of_mem hp hq⟩
  have key (j : Fin 3) :
    HasEndpoints (triangleLine j) (⋃ l ∈ {l | l ≠ j}, triangleLine l) triangleDomain
      fun p => (if p = triangleCorner j then 1 else 0) -
        if p = triangleCorner (j + 1) then 1 else 0 := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · beta_reduce
      rw [if_neg (ne_triangleCorner hp).1, if_neg (ne_triangleCorner hp).2, sub_self]
    · obtain ⟨χ, hχ, hL, e⟩ := exists_chart_triangle hp
      exact ⟨χ, hχ, hL, e.symm⟩
  exact ⟨fun h => ⟨h.2.1, fun j => congrFun
    (HasEndpoints.unique ((union_others _ j).symm ▸ h0.2) (h.2.2 j) (key j))⟩,
    fun h => ⟨h0, h.1, fun j => (funext (h.2 j)).symm ▸ key j⟩⟩

/-- It is a domain of triangles that connect its corners, in their clockwise order, and of no
others. -/
theorem isPolygonDomain_triangle_iff {x : Fin 2 → ℂ} {y : ℂ} :
    IsPolygonDomain (fun j (_ : Fin 1) => triangleLine j) ∅
        (fun i => SymmetricProductSpace.mk fun _ => x i) (SymmetricProductSpace.mk fun _ => y)
        triangleDomain ↔ y = 0 ∧ x 0 = I ∧ x 1 = 1 := by
  classical
  have hu (j : Fin 3) : curveUnion (fun _ : Fin 1 => triangleLine j) = triangleLine j :=
    iUnion_const _
  have hc (z p : ℂ) : ((SymmetricProductSpace.points
      (SymmetricProductSpace.mk fun _ : Fin 1 => z)).count p : ℤ) = if p = z then 1 else 0 := by
    rw [FloerAnalysis.DomainBoundary.count_points_mk, Finset.card_filter]
    simp [eq_comm]
  simp only [IsPolygonDomain, hu]
  refine isMultiDomain_triangle_iff.trans ⟨fun ⟨_, h⟩ => ?_, fun ⟨hy, hx, hx'⟩ =>
    ⟨fun _ h => h.elim,
    fun j p => ?_⟩⟩
  · have e0 : (if (0 : ℂ) = y then 1 else 0) - (if (0 : ℂ) = x 0 then 1 else 0) = (1 : ℤ) := by
      rw [← hc, ← hc]
      exact (h 0 0).trans (by simp [triangleCorner, Complex.ext_iff])
    have e1 : (if (I : ℂ) = x 0 then 1 else 0) - (if (I : ℂ) = x 1 then 1 else 0) = (1 : ℤ) := by
      rw [← hc, ← hc]
      exact (h 1 I).trans (by simp [triangleCorner, Complex.ext_iff])
    have e2 : (if (1 : ℂ) = x 1 then 1 else 0) - (if (1 : ℂ) = y then 1 else 0) = (1 : ℤ) := by
      rw [← hc, ← hc]
      exact (h 2 1).trans (by simp [triangleCorner])
    have one {p q : Prop} [Decidable p] [Decidable q]
        (h : (if p then 1 else 0) - (if q then 1 else 0) = (1 : ℤ)) : p := by
      by_contra hp
      rw [if_neg hp] at h
      split_ifs at h <;> omega
    exact ⟨(one e0).symm, (one e1).symm, (one e2).symm⟩
  · obtain rfl : x = fun i => triangleCorner i.succ := by
      funext i
      fin_cases i
      exacts [hx, hx']
    subst hy
    rw [← hc, ← hc]
    fin_cases j <;> rfl

/-! ### Two families -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- For two families the domains of polygons are the domains from one generator to another. -/
theorem isPolygonDomain_two_iff {a b : Fin d → Set S} {w : Set S} {x y : SymmetricProductSpace S d}
    {f : S → ℤ} : IsPolygonDomain ![a, b] w ![x] y f ↔ IsConnectingDomain a b w x y f := by
  classical
  have hU : ⋃ j, curveUnion (![a, b] j) = curveUnion a ∪ curveUnion b := by
    ext
    simp [Fin.exists_fin_two]
  have h0 : ⋃ j ∈ {j : Fin 2 | j ≠ 0}, curveUnion (![a, b] j) = curveUnion b := by
    ext
    simp [Fin.exists_fin_two]
  have h1 : ⋃ j ∈ {j : Fin 2 | j ≠ 1}, curveUnion (![a, b] j) = curveUnion a := by
    ext
    simp [Fin.exists_fin_two]
  refine and_congr (by rw [hU]) (and_congr_right fun _ => ?_)
  rw [Fin.forall_fin_two, h0, h1]
  exact ⟨fun h => h.1, fun h => ⟨h, (congrArg (HasEndpoints (curveUnion b) (curveUnion a) f)
    (funext fun p => neg_sub _ _)).mp h.swap⟩⟩

/-! ### Periodic domains -/

/-- The domains without corners are the multi-periodic domains, with the value zero on the
curves. -/
theorem isMultiDomain_zero_iff {n : ℕ} (D : MultiDiagram n) {f : D.Surface → ℤ} :
    IsMultiDomain (fun i => ⋃ c, range (D.curve i c)) (range D.w) 0 f ↔
      (∀ i c, ∀ p ∈ range (D.curve i c), f p = 0) ∧ D.IsMultiPeriodicDomain f := by
  set C : Fin n → Set D.Surface := fun i => ⋃ c, range (D.curve i c) with hC
  have hclosed (i : Fin n) : IsClosed (C i) := isClosed_iUnion_of_finite fun c =>
    (isCompact_range ((D.isCurveFamily_curve i).continuous c)).isClosed
  have hex (i : Fin n) : ∀ p ∈ C i ∩ ⋃ j ∈ {j | j ≠ i}, C j, ∃ c,
      Manifold3.IsCrossingChart univ (C i) (⋃ j ∈ {j | j ≠ i}, C j) p c ∧
      ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c.symm z : D.Surface)) L 0 ∧ 0 < L.det :=
        by
    rintro p ⟨hp, hp'⟩
    obtain ⟨m, u, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨j, hj, hp'⟩ := mem_iUnion₂.1 hp'
    obtain ⟨m', v, hv⟩ := mem_iUnion.1 hp'
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
    have hopen : IsOpen (⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, C l)ᶜ :=
      ((toFinite _).isClosed_biUnion fun l _ => hclosed l).isOpen_compl
    have hmem : D.curve i m (Circle.exp θ) ∈ (⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, C l)ᶜ := by
      intro h
      obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
      obtain ⟨m'', h⟩ := mem_iUnion.1 h
      have := D.no_triple_point i j l hj.symm hl.2.symm hl.1.symm m m' m''
      exact (this ▸ ⟨⟨mem_range_self _, hv ▸ mem_range_self _⟩, h⟩ :
        D.curve i m (Circle.exp θ) ∈ (∅ : Set D.Surface))
    obtain ⟨-, -, Ψ, -, -, -, -, hΨ, hsub, -, -, hax⟩ := exists_straightening_crossing
      (n := 1) one_ne_zero (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.transverse i j hj.symm) (D.isCurveFamily_curve i).contMDiff
        (D.isCurveFamily_curve j).contMDiff
      hv.symm (hopen.mem_nhds hmem)
    refine ⟨_, exists_chart_of_isStraightening one_ne_zero hΨ fun x hx => ⟨(hax x hx).1, ?_⟩⟩
    rw [← (hax x hx).2]
    refine ⟨fun h => ?_, fun h => mem_iUnion₂.2 ⟨j, hj, h⟩⟩
    obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
    by_contra hne
    exact hsub hx (mem_iUnion₂.2 ⟨l, ⟨hl, fun e => hne (e ▸ h)⟩, h⟩)
  constructor
  · intro h
    exact ⟨fun i c p hp => h.1.1 p (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨c, hp⟩⟩), fun i =>
      ((hasEndpoints_zero_iff (hex i)).1 ⟨(union_others C i).symm ▸ h.1, h.2.1, h.2.2 i⟩).2⟩
  · rintro ⟨h0, h⟩
    have hC0 (p : D.Surface) (hp : p ∈ ⋃ i, C i) : f p = 0 := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨c, hc⟩ := mem_iUnion.1 hi
      exact h0 i c p hc
    have h' (i : Fin n) := (hasEndpoints_zero_iff (hex i)).2
      ⟨fun p hp => hC0 p (union_others C i ▸ hp), h i⟩
    have i₀ : Fin n := ⟨0, by have := D.two_le; omega⟩
    exact ⟨union_others C i₀ ▸ (h' i₀).1, (h' i₀).2.1, fun i => (h' i).2.2⟩

end

end Published2.PolygonDomainSanity

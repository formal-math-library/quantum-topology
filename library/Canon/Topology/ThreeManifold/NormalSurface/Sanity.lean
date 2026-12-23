import Canon.Topology.ThreeManifold.NormalSurface
import Mathlib.Tactic.Linarith

namespace HakenConeChecks

open HakenCone

/-- The vertex set `{0, 1, 2, 3}` of a single tetrahedron. -/
abbrev T0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- Sanity: a tetrahedron has seven disk types (HLP p. 11: four triangles and three
quadrilaterals). -/
theorem card_diskTypes_T0 : Fintype.card (PLManifold.DiskType T0) = 7 := by decide

/-- Sanity: three of the seven disk types are quadrilaterals (HLP p. 11). -/
theorem card_quadTypes_T0 :
    ((Finset.univ : Finset (PLManifold.DiskType T0)).filter
      fun d => d.IsQuadrilateral).card = 3 := by decide

/-- Sanity: four of the seven disk types are triangles, cutting off one vertex (HLP p. 11). -/
theorem card_triangleTypes_T0 :
    ((Finset.univ : Finset (PLManifold.DiskType T0)).filter fun d => d.IsTriangle).card = 4 := by
  decide

/-- Sanity: on each face of a tetrahedron, exactly two of the seven disk types cut off a given
corner (HLP p. 15). -/
theorem cutsCorner_two : ∀ F ∈ T0.powerset, F.card = 3 → ∀ w ∈ F,
    ((Finset.univ : Finset (PLManifold.DiskType T0)).filter
      (fun d => CutsCorner d.1 F w)).card = 2 := by decide

/-- Sanity: the triangle at `3` does not meet the face `{0, 1, 2}` opposite `3`. -/
theorem not_cutsCorner_opposite : ∀ w ∈ ({0, 1, 2} : Finset (Fin 4)),
    ¬ CutsCorner (s({3}, {0, 1, 2}) : Sym2 (Finset (Fin 4))) {0, 1, 2} w := by decide

/-- Membership in the Haken normal cone, unfolded. -/
theorem mem_hakenNormalCone {V : Type*} [DecidableEq V] (𝒯 : Finset (Finset V))
    (v : NormalIndex 𝒯 → ℝ) : v ∈ hakenNormalCone 𝒯 ↔ (∀ i, 0 ≤ v i) ∧ IsMatching 𝒯 v :=
  Iff.rfl

/-- Sanity: the Haken normal cone is pointed, it contains no line (HLP p. 15). If both `v` and
`-v` lie in the cone, then every coordinate is nonnegative and nonpositive, so `v = 0`. -/
theorem hakenNormalCone_pointed {V : Type*} [DecidableEq V] (𝒯 : Finset (Finset V))
    (v : NormalIndex 𝒯 → ℝ) (h₁ : v ∈ hakenNormalCone 𝒯) (h₂ : -v ∈ hakenNormalCone 𝒯) :
    v = 0 := by
  funext i
  have a := ((mem_hakenNormalCone 𝒯 v).1 h₁).1 i
  have b := ((mem_hakenNormalCone 𝒯 (-v)).1 h₂).1 i
  simp only [Pi.neg_apply, Left.nonneg_neg_iff] at b
  exact le_antisymm b a

/-- Two tetrahedra `{0, 1, 2, 3}` and `{0, 1, 2, 4}` with the common face `{0, 1, 2}`. -/
abbrev twoTets : Finset (Finset (Fin 5)) := {{0, 1, 2, 3}, {0, 1, 2, 4}}

/-- Integral normal coordinates on `twoTets` with one disk of type `p` in the tetrahedron `T`
for each pair `(T, p)` listed in `L`. -/
def coords (L : List (Finset (Fin 5) × Sym2 (Finset (Fin 5)))) :
    NormalIndex twoTets → ℤ :=
  fun i => if ((i.1 : Finset (Fin 5)), i.2.1) ∈ L then 1 else 0

/-- Sanity: the link of the vertex `3` (one triangle at `3`, off the common face) satisfies the
matching conditions. -/
theorem isMatching_link3 : IsMatching twoTets (coords [({0, 1, 2, 3}, s({3}, {0, 1, 2}))]) := by
  unfold IsMatching; decide

/-- Sanity: the link of the vertex `0` (a triangle at `0` in each tetrahedron) satisfies the
matching conditions. -/
theorem isMatching_link0 : IsMatching twoTets
    (coords [({0, 1, 2, 3}, s({0}, {1, 2, 3})), ({0, 1, 2, 4}, s({0}, {1, 2, 4}))]) := by
  unfold IsMatching; decide

/-- Non-example: a single triangle at the corner `0` of the common face, in one
tetrahedron only, breaks the matching conditions. -/
theorem not_isMatching_half0 :
    ¬ IsMatching twoTets (coords [({0, 1, 2, 3}, s({0}, {1, 2, 3}))]) := by
  unfold IsMatching; decide

/-- Sanity: a triangle in one tetrahedron is matched across the common face by a quadrilateral
of the other: the triangle at `0` in `{0, 1, 2, 3}` and the quadrilateral `{0, 4} | {1, 2}` in
`{0, 1, 2, 4}` both cut off the corner `0` of `{0, 1, 2}` and no other corner. A reading that
matches disk types one by one (triangle with triangle) fails here. -/
theorem isMatching_tri_quad : IsMatching twoTets
    (coords [({0, 1, 2, 3}, s({0}, {1, 2, 3})), ({0, 1, 2, 4}, s({0, 4}, {1, 2}))]) := by
  unfold IsMatching; decide

/-- Sanity: two tetrahedra carry `7t = 14` normal coordinates (HLP p. 11). -/
theorem card_normalIndex_twoTets : Fintype.card (NormalIndex twoTets) = 14 := by decide

/-- Sanity: in the link of the vertex `0`, the first tetrahedron produces one edge cutting off
the corner `0` of the common face and none cutting off the corner `1`. -/
theorem arcCount_link0 :
    arcCount twoTets (coords [({0, 1, 2, 3}, s({0}, {1, 2, 3})), ({0, 1, 2, 4}, s({0}, {1, 2, 4}))])
      ⟨{0, 1, 2, 3}, by decide⟩ {0, 1, 2} 0 = 1 ∧
    arcCount twoTets (coords [({0, 1, 2, 3}, s({0}, {1, 2, 3})), ({0, 1, 2, 4}, s({0}, {1, 2, 4}))])
      ⟨{0, 1, 2, 3}, by decide⟩ {0, 1, 2} 1 = 0 := by
  decide

/-- Sanity: the real cone contains the link of the vertex `0`, carried from the integral
matching conditions. -/
theorem link0_mem_cone : (fun i => ((coords [({0, 1, 2, 3}, s({0}, {1, 2, 3})),
    ({0, 1, 2, 4}, s({0}, {1, 2, 4}))] i : ℤ) : ℝ)) ∈ hakenNormalCone twoTets := by
  refine (mem_hakenNormalCone _ _).2 ⟨fun i => ?_, IsMatching.map _ (Int.castAddHom ℝ)
    isMatching_link0⟩
  simp only [coords]
  split_ifs <;> norm_num

/-- Sanity (non-example): the real cone does not contain a single triangle at a corner of the
common face. -/
theorem half0_not_mem_cone : (fun i => ((coords [({0, 1, 2, 3}, s({0}, {1, 2, 3}))] i : ℤ) : ℝ))
    ∉ hakenNormalCone twoTets := by
  intro h
  apply not_isMatching_half0
  intro T₁ T₂ F hF hF₂ hc w hw
  have e := ((mem_hakenNormalCone _ _).1 h).2 T₁ T₂ F hF hF₂ hc w hw
  have h₁ := arcCount_map _ (Int.castAddHom ℝ) (coords [({0, 1, 2, 3}, s({0}, {1, 2, 3}))]) T₁ F w
  have h₂ := arcCount_map _ (Int.castAddHom ℝ) (coords [({0, 1, 2, 3}, s({0}, {1, 2, 3}))]) T₂ F w
  simp only [Int.coe_castAddHom] at h₁ h₂
  rw [h₁, h₂] at e
  exact Int.cast_injective e

/-- Non-example: on two tetrahedra, where a matching equation binds, the ray of a single
triangle at a corner of the common face is no extremal ray of the Haken normal cone, though it is a
coordinate ray: an extremal ray lies in the cone. -/
theorem not_isExtremalRay_half0 :
    ¬ IsExtremalRay (hakenNormalCone twoTets)
      (PointedCone.hull ℝ {fun i => ((coords [({0, 1, 2, 3}, s({0}, {1, 2, 3}))] i : ℤ) : ℝ)}) :=
  fun h => half0_not_mem_cone (h.2.le (Submodule.subset_span rfl))

/-- A single tetrahedron. -/
abbrev oneTet : Finset (Finset (Fin 4)) := {T0}

/-- For a single tetrahedron the matching conditions are empty. -/
theorem isMatching_oneTet {R : Type*} [AddCommMonoid R] (v : NormalIndex oneTet → R) :
    IsMatching oneTet v := by
  intro T₁ T₂ F _ _ _ w _
  have : T₁ = T₂ :=
    Subtype.ext ((Finset.mem_singleton.1 T₁.2).trans (Finset.mem_singleton.1 T₂.2).symm)
  rw [this]

/-- For a single tetrahedron the Haken normal cone is the orthant. -/
theorem mem_oneTet (v : NormalIndex oneTet → ℝ) :
    v ∈ hakenNormalCone oneTet ↔ ∀ i, 0 ≤ v i :=
  ⟨fun h => h.1, fun h => ⟨h, isMatching_oneTet v⟩⟩

/-- The tetrahedron `T0` as an element of `oneTet`. -/
abbrev t0 : oneTet := ⟨T0, Finset.mem_singleton_self _⟩

/-- The triangle type at the vertex `0` of `T0`. -/
abbrev tri0 : NormalIndex oneTet := ⟨t0, ⟨s({0}, {1, 2, 3}), by decide⟩⟩

/-- The quadrilateral type `{0, 1} | {2, 3}` of `T0`. -/
abbrev quad01 : NormalIndex oneTet := ⟨t0, ⟨s({0, 1}, {2, 3}), by decide⟩⟩

/-- The quadrilateral type `{0, 2} | {1, 3}` of `T0`. -/
abbrev quad02 : NormalIndex oneTet := ⟨t0, ⟨s({0, 2}, {1, 3}), by decide⟩⟩

/-- A coordinate ray of the orthant is an extremal ray of the Haken normal cone of one
tetrahedron. -/
theorem isExtremalRay_single (i : NormalIndex oneTet) :
    IsExtremalRay (hakenNormalCone oneTet) (PointedCone.hull ℝ {Pi.single i (1 : ℝ)}) := by
  refine ⟨⟨_, fun h => by simpa using congrFun h i, rfl⟩, ⟨?_, ?_⟩⟩
  · rw [PointedCone.hull, Submodule.span_le, Set.singleton_subset_iff]
    refine (mem_oneTet _).2 fun j => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · intro x y a hx hy ha hxy
    rw [PointedCone.hull, Submodule.mem_span_singleton] at hxy ⊢
    obtain ⟨b, hb⟩ := hxy
    refine ⟨⟨x i, (mem_oneTet x).1 hx i⟩, ?_⟩
    funext j
    by_cases h : j = i
    · subst h
      change x j * Pi.single (M := fun _ => ℝ) j (1 : ℝ) j = x j
      simp
    · have e := congrFun hb j
      have hxj := (mem_oneTet x).1 hx j
      have hyj := (mem_oneTet y).1 hy j
      change (b : ℝ) * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j = (a : ℝ) * x j + y j at e
      change x i * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j = x j
      have ha' : (0 : ℝ) < a := ha
      simp only [Pi.single_apply, h, if_false, mul_zero] at e ⊢
      have hx0 : x j ≤ 0 := by
        by_contra hc
        have := mul_pos ha' (lt_of_not_ge hc)
        linarith
      linarith

/-- The vector `Pi.single i 1` lies on its own coordinate ray. -/
theorem single_mem_hull (i : NormalIndex oneTet) :
    Pi.single (M := fun _ => ℝ) i 1 ∈ PointedCone.hull ℝ {Pi.single (M := fun _ => ℝ) i 1} :=
  Submodule.subset_span rfl

/-- Sanity (non-example): the ray through the sum of the triangle and a quadrilateral coordinate
vector is not a face of the orthant, so not an extremal ray. -/
theorem not_isExtremalRay_sum :
    ¬ IsExtremalRay (hakenNormalCone oneTet)
      (PointedCone.hull ℝ {Pi.single (M := fun _ => ℝ) tri0 1 +
        Pi.single (M := fun _ => ℝ) quad01 1}) := by
  rintro ⟨-, hF⟩
  have hne : tri0 ≠ quad01 := by decide
  have hx : Pi.single (M := fun _ => ℝ) tri0 1 ∈ hakenNormalCone oneTet := by
    refine (mem_oneTet _).2 fun j => ?_
    by_cases h : j = tri0
    · subst h; simp
    · simp [h]
  have hy : Pi.single (M := fun _ => ℝ) quad01 1 ∈ hakenNormalCone oneTet := by
    refine (mem_oneTet _).2 fun j => ?_
    by_cases h : j = quad01
    · subst h; simp
    · simp [h]
  have hxy : (1 : ℝ) • Pi.single (M := fun _ => ℝ) tri0 1 + Pi.single (M := fun _ => ℝ) quad01 1
      ∈ PointedCone.hull ℝ {Pi.single (M := fun _ => ℝ) tri0 1 +
        Pi.single (M := fun _ => ℝ) quad01 1} := by
    rw [one_smul]; exact Submodule.subset_span rfl
  have hmem := hF.mem_of_smul_add_mem hx hy one_pos hxy
  rw [PointedCone.hull, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have e1 := congrFun hc tri0
  have e2 := congrFun hc quad01
  change (c : ℝ) * (Pi.single (M := fun _ => ℝ) tri0 1 tri0 +
    Pi.single (M := fun _ => ℝ) quad01 1 tri0) = Pi.single (M := fun _ => ℝ) tri0 1 tri0 at e1
  change (c : ℝ) * (Pi.single (M := fun _ => ℝ) tri0 1 quad01 +
    Pi.single (M := fun _ => ℝ) quad01 1 quad01) =
      Pi.single (M := fun _ => ℝ) tri0 1 quad01 at e2
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm] at e1 e2
  simp at e1 e2
  rw [e2] at e1
  norm_num at e1

/-- Integral normal coordinates on one tetrahedron: `n` disks of the type `i`. -/
def single (i : NormalIndex oneTet) (n : ℤ) : NormalIndex oneTet → ℤ := Pi.single i n

/-- The real vector of `single i n`. -/
theorem cast_single (i : NormalIndex oneTet) (n : ℤ) :
    (fun j => ((single i n j : ℤ) : ℝ)) = (n : ℝ) • Pi.single (M := fun _ => ℝ) i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [single]
  · simp [single, h]

/-- Sanity: one triangle disk at `0` is a vertex solution (the link of a vertex). -/
theorem isVertexSolution_tri0 : IsVertexSolution oneTet (single tri0 1) := by
  refine ⟨?_, _, isExtremalRay_single tri0, ?_⟩
  · intro T p q hp _ hpv _
    exfalso
    apply hpv
    have : (⟨T, p⟩ : NormalIndex oneTet) ≠ tri0 := by
      rintro h
      have hT : T = t0 := Subtype.ext (Finset.mem_singleton.1 T.2)
      subst hT
      have hp' : p = tri0.2 := eq_of_heq (Sigma.mk.inj h).2
      subst hp'
      revert hp; decide
    simp [single, this]
  · rw [cast_single, Int.cast_one, one_smul]; exact single_mem_hull tri0

/-- Non-example: two quadrilaterals of different types in one tetrahedron break the
quadrilateral conditions. -/
theorem not_quad_two :
    ¬ SatisfiesQuadConditions oneTet (fun i => single quad01 1 i + single quad02 1 i) := by
  intro h
  have := h t0 quad01.2 quad02.2 (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- Sanity (non-example): two quadrilaterals of different types are not a vertex solution,
although their sum lies in the cone (`quad_sum_mem_hakenNormalCone` below): admissibility asks
the quadrilateral conditions. -/
theorem not_isVertexSolution_quad_two :
    ¬ IsVertexSolution oneTet (fun i => single quad01 1 i + single quad02 1 i) :=
  fun h => not_quad_two h.1

/-- Sanity: the triangle coordinate is a minimal vertex solution of the orthant. -/
theorem isMinimalVertexSolution_tri0 :
    IsMinimalVertexSolution (hakenNormalCone oneTet) (single tri0 1) := by
  refine ⟨fun h => by simpa [single] using congrFun h tri0, _, isExtremalRay_single tri0, ?_, ?_⟩
  · rw [cast_single, Int.cast_one, one_smul]; exact single_mem_hull tri0
  · intro u hu hmem
    rw [PointedCone.hull, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, ?_, ?_⟩
    · have e := congrFun ha tri0
      change (a : ℝ) * Pi.single (M := fun _ => ℝ) tri0 1 tri0 = (u tri0 : ℝ) at e
      simp only [Pi.single_eq_same, mul_one] at e
      have hu0 : u tri0 ≠ 0 := by
        intro h0
        apply hu
        funext j
        have ej := congrFun ha j
        by_cases hj : j = tri0
        · subst hj; exact h0
        · change (a : ℝ) * Pi.single (M := fun _ => ℝ) tri0 1 j = (u j : ℝ) at ej
          simp only [Pi.single_apply, hj, if_false, mul_zero] at ej
          exact_mod_cast ej.symm
      have hpos : (0 : ℝ) ≤ (u tri0 : ℝ) := e ▸ a.2
      have : (1 : ℤ) ≤ u tri0 := by
        have : (0 : ℤ) ≤ u tri0 := by exact_mod_cast hpos
        omega
      rw [e]; exact_mod_cast this
    · rw [cast_single, Int.cast_one, one_smul, ← ha]
      rfl

/-- Non-example: two triangle disks at `0` form a vertex solution that is not minimal:
the single triangle is a smaller integral point of its ray. -/
theorem not_isMinimalVertexSolution_two :
    ¬ IsMinimalVertexSolution (hakenNormalCone oneTet) (single tri0 2) := by
  rintro ⟨-, R, -, hv, hmin⟩
  obtain ⟨c, hc, he⟩ := hmin (single tri0 1) (fun h => by simpa [single] using congrFun h tri0)
    (by
      have hR := PointedCone.smul_mem R (by norm_num : (0 : ℝ) ≤ 1 / 2) hv
      convert hR using 1
      funext j
      change _ = (1 / 2 : ℝ) * _
      by_cases h : j = tri0
      · subst h; simp [single]
      · simp [single, h])
  have e := congrFun he tri0
  simp [single] at e
  linarith

/-- Sanity: the triangle coordinate is a fundamental vertex solution of the Haken normal cone of
one tetrahedron (HLP p. 16: a minimal vertex solution of `C_M`). -/
theorem isFundamentalVertexSolution_tri0 : IsFundamentalVertexSolution oneTet (single tri0 1) :=
  isMinimalVertexSolution_tri0

/-- Sanity (non-example): two triangle disks at `0`, a vertex solution, are not a fundamental
vertex solution: a reading of ⸤fundamental⸥ as ⸤vertex solution⸥ fails here. -/
theorem not_isFundamentalVertexSolution_two :
    ¬ IsFundamentalVertexSolution oneTet (single tri0 2) :=
  not_isMinimalVertexSolution_two

/-- Sanity: two triangle disks at `0` still form a vertex solution. -/
theorem isVertexSolution_two : IsVertexSolution oneTet (single tri0 2) := by
  refine ⟨?_, _, isExtremalRay_single tri0, ?_⟩
  · intro T p q hp _ hpv _
    exfalso
    apply hpv
    have : (⟨T, p⟩ : NormalIndex oneTet) ≠ tri0 := by
      rintro h
      have hT : T = t0 := Subtype.ext (Finset.mem_singleton.1 T.2)
      subst hT
      have hp' : p = tri0.2 := eq_of_heq (Sigma.mk.inj h).2
      subst hp'
      revert hp; decide
    simp [single, this]
  · rw [cast_single]
    exact Submodule.smul_mem _ (⟨2, by norm_num⟩ : {c : ℝ // 0 ≤ c}) (single_mem_hull tri0)

/-- The quadrilateral type `{0, 3} | {1, 2}` of `T0`. -/
abbrev quad03 : NormalIndex oneTet := ⟨t0, ⟨s({0, 3}, {1, 2}), by decide⟩⟩

/-- Sanity: two squares of different types in a tetrahedron are incompatible (Lackenby p. 24,
where quadrilaterals of different types in the same tetrahedron are declared incompatible). -/
theorem incompatible_quad01_quad02 : Incompatible oneTet quad01 quad02 := by decide

/-- Sanity (non-example): a triangle and a square are not incompatible. -/
theorem not_incompatible_tri0_quad01 : ¬ Incompatible oneTet tri0 quad01 := by decide

/-- Sanity (non-example): two squares of the same type are not incompatible (they are
parallel); a reading that calls any two squares incompatible fails here. -/
theorem not_incompatible_quad01_self : ¬ Incompatible oneTet quad01 quad01 := by decide

/-- Sanity: a tetrahedron has exactly six ordered incompatible pairs of disc types, the ordered
pairs of distinct squares among its three square types. -/
theorem card_incompatible_oneTet :
    ((Finset.univ : Finset (NormalIndex oneTet × NormalIndex oneTet)).filter
      fun p => Incompatible oneTet p.1 p.2).card = 6 := by decide

/-- Two normal coordinates of one tetrahedron with the same disc type are equal. -/
theorem eq_of_val {i k : NormalIndex oneTet} (h : i.2.1 = k.2.1) : i = k := by
  obtain ⟨T, p⟩ := i
  obtain ⟨T', q⟩ := k
  have hT : T = T' :=
    Subtype.ext ((Finset.mem_singleton.1 T.2).trans (Finset.mem_singleton.1 T'.2).symm)
  subst hT
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))

/-- Sanity: `{quad01, quad02}` meets every incompatible pair of a tetrahedron. -/
theorem covers_quad01_quad02 : CoversIncompatible oneTet {quad01, quad02} := by
  have key : ∀ i ∈ (Finset.univ : Finset (NormalIndex oneTet)),
      ∀ j ∈ (Finset.univ : Finset (NormalIndex oneTet)), Incompatible oneTet i j →
        (i.2.1 = quad01.2.1 ∨ i.2.1 = quad02.2.1) ∨
          (j.2.1 = quad01.2.1 ∨ j.2.1 = quad02.2.1) := by decide
  intro i j h
  rcases key i (Finset.mem_univ _) j (Finset.mem_univ _) h with (e | e) | (e | e)
  · exact Or.inl (eq_of_val e ▸ Finset.mem_insert_self _ _)
  · exact Or.inl (eq_of_val e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Or.inr (eq_of_val e ▸ Finset.mem_insert_self _ _)
  · exact Or.inr (eq_of_val e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Sanity (non-example): a single square type does not meet the pair of the two others. -/
theorem not_covers_quad01 : ¬ CoversIncompatible oneTet {quad01} := by decide

/-- Sanity (non-example): for one tetrahedron the empty set does not cover the incompatible
pairs, so `∅` is not among the sets `Z` the print admits. -/
theorem not_covers_empty : ¬ CoversIncompatible oneTet ∅ := by decide

/-- Sanity: for every family of tetrahedra, `𝒩_∅` is the Haken normal cone. -/
theorem solutionCone_empty {V : Type*} [DecidableEq V] (𝒯 : Finset (Finset V)) :
    solutionCone 𝒯 ∅ = hakenNormalCone 𝒯 := by
  ext v
  rw [mem_solutionCone]
  simp

/-- A coordinate vector of one tetrahedron satisfies the quadrilateral conditions. -/
theorem satisfiesQuadConditions_single (i : NormalIndex oneTet) :
    SatisfiesQuadConditions oneTet (Pi.single (M := fun _ => ℝ) i 1) := by
  intro T p q _ _ hp hq
  have e1 : (⟨T, p⟩ : NormalIndex oneTet) = i := by
    by_contra h; exact hp (by simp [h])
  have e2 : (⟨T, q⟩ : NormalIndex oneTet) = i := by
    by_contra h; exact hq (by simp [h])
  exact eq_of_heq (Sigma.mk.inj_iff.1 (e1.trans e2.symm)).2

/-- A coordinate vector of one tetrahedron lies in the Haken normal cone. -/
theorem single_mem_hakenNormalCone (i : NormalIndex oneTet) :
    Pi.single (M := fun _ => ℝ) i 1 ∈ hakenNormalCone oneTet := by
  refine (mem_oneTet _).2 fun j => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Sanity: the sum of two squares of different types lies in the Haken normal cone of one
tetrahedron (the cone asks no quadrilateral conditions). -/
theorem quad_sum_mem_hakenNormalCone :
    Pi.single (M := fun _ => ℝ) quad01 1 + Pi.single (M := fun _ => ℝ) quad02 1 ∈
      hakenNormalCone oneTet :=
  (hakenNormalCone oneTet).add_mem (single_mem_hakenNormalCone quad01)
    (single_mem_hakenNormalCone quad02)

/-- Non-example: a triangle plus a quadrilateral is not a vertex solution of one
tetrahedron: no extremal ray holds it. -/
theorem not_isVertexSolution_tri_quad :
    ¬ IsVertexSolution oneTet (fun i => single tri0 1 i + single quad01 1 i) := by
  rintro ⟨-, R, ⟨⟨w, -, rfl⟩, hF⟩, hv⟩
  have hne : tri0 ≠ quad01 := by decide
  have hcast : (fun i => ((single tri0 1 i + single quad01 1 i : ℤ) : ℝ)) =
      Pi.single (M := fun _ => ℝ) tri0 1 + Pi.single (M := fun _ => ℝ) quad01 1 := by
    funext j
    simp only [Int.cast_add, Pi.add_apply]
    rw [congrFun (cast_single tri0 1) j, congrFun (cast_single quad01 1) j]
    simp
  rw [hcast] at hv
  have hxy : (1 : ℝ) • Pi.single (M := fun _ => ℝ) tri0 1 + Pi.single (M := fun _ => ℝ) quad01 1
      ∈ PointedCone.hull ℝ {w} := by rw [one_smul]; exact hv
  have hyx : (1 : ℝ) • Pi.single (M := fun _ => ℝ) quad01 1 + Pi.single (M := fun _ => ℝ) tri0 1
      ∈ PointedCone.hull ℝ {w} := by rw [one_smul, add_comm]; exact hv
  have hx := hF.mem_of_smul_add_mem (single_mem_hakenNormalCone tri0)
    (single_mem_hakenNormalCone quad01) one_pos hxy
  have hy := hF.mem_of_smul_add_mem (single_mem_hakenNormalCone quad01)
    (single_mem_hakenNormalCone tri0) one_pos hyx
  rw [PointedCone.hull, Submodule.mem_span_singleton] at hx hy
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have e1 := congrFun ha tri0
  have e3 := congrFun hb tri0
  have e4 := congrFun hb quad01
  change (a : ℝ) * w tri0 = Pi.single (M := fun _ => ℝ) tri0 1 tri0 at e1
  change (b : ℝ) * w tri0 = Pi.single (M := fun _ => ℝ) quad01 1 tri0 at e3
  change (b : ℝ) * w quad01 = Pi.single (M := fun _ => ℝ) quad01 1 quad01 at e4
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at e1 e3 e4
  have hb0 : (b : ℝ) = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · exact h
    · rw [h, mul_zero] at e1; norm_num at e1
  rw [hb0, zero_mul] at e4
  norm_num at e4

/-- Sanity: every coordinate vector of one tetrahedron lies in `𝒩`. -/
theorem single_mem_normalSolutionSpace (i : NormalIndex oneTet) :
    Pi.single (M := fun _ => ℝ) i 1 ∈ normalSolutionSpace oneTet :=
  ⟨single_mem_hakenNormalCone i, satisfiesQuadConditions_single i⟩

/-- Sanity (non-example): the sum of two squares of different types is not in `𝒩`, though
each summand is: for one tetrahedron `𝒩` is no cone (a reading of `𝒩` as the cone `C_M` fails
here). -/
theorem not_mem_normalSolutionSpace_quad_sum :
    Pi.single (M := fun _ => ℝ) quad01 1 + Pi.single (M := fun _ => ℝ) quad02 1 ∉
      normalSolutionSpace oneTet := by
  rintro ⟨-, h⟩
  have hne : quad01 ≠ quad02 := by decide
  have h1 : (Pi.single (M := fun _ => ℝ) quad01 1 + Pi.single (M := fun _ => ℝ) quad02 1)
      quad01 ≠ 0 := by simp [Pi.single_eq_of_ne hne]
  have h2 : (Pi.single (M := fun _ => ℝ) quad01 1 + Pi.single (M := fun _ => ℝ) quad02 1)
      quad02 ≠ 0 := by simp [Pi.single_eq_of_ne hne.symm]
  have := h t0 quad01.2 quad02.2 (by decide) (by decide) h1 h2
  revert this; decide

/-- Sanity: the printed claim that `𝒩` is the union of the `𝒩_Z` over the sets `Z` covering
the incompatible pairs (Lackenby p. 25), for every family of tetrahedra. -/
theorem normalSolutionSpace_eq_iUnion {V : Type*} [DecidableEq V] (𝒯 : Finset (Finset V)) :
    normalSolutionSpace 𝒯 = ⋃ (Z : Finset (NormalIndex 𝒯)) (_ : CoversIncompatible 𝒯 Z),
      (solutionCone 𝒯 Z : Set (NormalIndex 𝒯 → ℝ)) := by
  classical
  ext v
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨hC, hQ⟩
    refine ⟨Finset.univ.filter fun i => v i = 0, fun i j hij => ?_, hC, fun i hi => ?_⟩
    · rcases (satisfiesQuadConditions_iff 𝒯 v).1 hQ i j hij with e | e
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
    · exact (Finset.mem_filter.1 hi).2
  · rintro ⟨Z, hZ, hv⟩
    rw [SetLike.mem_coe, mem_solutionCone] at hv
    exact ⟨hv.1, (satisfiesQuadConditions_iff 𝒯 v).2 fun i j hij =>
      (hZ i j hij).imp (hv.2 i) (hv.2 j)⟩

/-- The real vectors that satisfy the matching equations and whose coordinates in `Z` are
zero: a linear subspace of `ℝ^k`. -/
def matchingSubspace {V : Type*} [DecidableEq V] (𝒯 : Finset (Finset V))
    (Z : Finset (NormalIndex 𝒯)) : Submodule ℝ (NormalIndex 𝒯 → ℝ) where
  carrier := {v | IsMatching 𝒯 v ∧ ∀ i ∈ Z, v i = 0}
  add_mem' {v w} hv hw := by
    refine ⟨fun T₁ T₂ F hF hF₂ hc x hx => ?_, fun i hi => ?_⟩
    · rw [arcCount_add, arcCount_add, hv.1 T₁ T₂ F hF hF₂ hc x hx, hw.1 T₁ T₂ F hF hF₂ hc x hx]
    · change v i + w i = 0
      rw [hv.2 i hi, hw.2 i hi, add_zero]
  zero_mem' := ⟨fun _ _ _ _ _ _ _ _ => by
    simp only [arcCount, Pi.zero_apply, Finset.sum_const_zero], fun _ _ => rfl⟩
  smul_mem' c v hv := by
    refine ⟨fun T₁ T₂ F hF hF₂ hc x hx => ?_, fun i hi => ?_⟩
    · rw [arcCount_smul, arcCount_smul, hv.1 T₁ T₂ F hF hF₂ hc x hx]
    · change c * v i = 0
      rw [hv.2 i hi, mul_zero]

/-- Sanity: the printed claim that `𝒩_Z` is the intersection of a linear subspace of `ℝ^k`
(here `matchingSubspace 𝒯 Z`) with the non-negative quadrant (Lackenby p. 25), for every family
of tetrahedra and every `Z`. -/
theorem solutionCone_eq_subspace_inter_orthant {V : Type*} [DecidableEq V]
    (𝒯 : Finset (Finset V)) (Z : Finset (NormalIndex 𝒯)) :
    (solutionCone 𝒯 Z : Set (NormalIndex 𝒯 → ℝ)) =
      (matchingSubspace 𝒯 Z : Set (NormalIndex 𝒯 → ℝ)) ∩ {v | ∀ i, 0 ≤ v i} := by
  ext v
  exact ⟨fun ⟨⟨h0, hm⟩, hZ⟩ => ⟨⟨hm, hZ⟩, h0⟩, fun ⟨⟨hm, hZ⟩, h0⟩ => ⟨⟨h0, hm⟩, hZ⟩⟩

/-- Sanity: the subspace of `solutionCone_eq_subspace_inter_orthant` is proper for one
tetrahedron and `Z = {quad02, quad03}`: the square `quad02` lies outside it. -/
theorem quad02_not_mem_matchingSubspace :
    Pi.single (M := fun _ => ℝ) quad02 1 ∉ matchingSubspace oneTet {quad02, quad03} := by
  intro h
  have := h.2 quad02 (by decide)
  simp at this

/-- Sanity: with `Z = {quad02, quad03}`, the square `quad01` lies in `𝒩_Z`. -/
theorem quad01_mem_solutionCone :
    Pi.single (M := fun _ => ℝ) quad01 1 ∈ solutionCone oneTet {quad02, quad03} := by
  refine (mem_solutionCone _ _ _).2 ⟨single_mem_hakenNormalCone quad01, fun i hi => ?_⟩
  have hi' : i ≠ quad01 := by
    rintro rfl; revert hi; decide
  simp [hi']

/-- Sanity (non-example): with `Z = {quad02, quad03}`, the square `quad02` does not lie in
`𝒩_Z`: the coordinates in `Z` are forced to be zero (not those outside `Z`). -/
theorem quad02_not_mem_solutionCone :
    Pi.single (M := fun _ => ℝ) quad02 1 ∉ solutionCone oneTet {quad02, quad03} := by
  intro h
  have := ((mem_solutionCone _ _ _).1 h).2 quad02 (by decide)
  simp at this

/-- Sanity: `{quad02, quad03}` covers the incompatible pairs, so `𝒩_Z` is one of the printed
cones. -/
theorem covers_quad02_quad03 : CoversIncompatible oneTet {quad02, quad03} := by
  have key : ∀ i ∈ (Finset.univ : Finset (NormalIndex oneTet)),
      ∀ j ∈ (Finset.univ : Finset (NormalIndex oneTet)), Incompatible oneTet i j →
        (i.2.1 = quad02.2.1 ∨ i.2.1 = quad03.2.1) ∨
          (j.2.1 = quad02.2.1 ∨ j.2.1 = quad03.2.1) := by decide
  intro i j h
  rcases key i (Finset.mem_univ _) j (Finset.mem_univ _) h with (e | e) | (e | e)
  · exact Or.inl (eq_of_val e ▸ Finset.mem_insert_self _ _)
  · exact Or.inl (eq_of_val e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Or.inr (eq_of_val e ▸ Finset.mem_insert_self _ _)
  · exact Or.inr (eq_of_val e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Sanity: the triangle coordinate vector lies in `P_Z` for `Z = {quad02, quad03}`. -/
theorem tri0_mem_solutionPolytope :
    Pi.single (M := fun _ => ℝ) tri0 1 ∈ solutionPolytope oneTet {quad02, quad03} := by
  refine ⟨(mem_solutionCone _ _ _).2 ⟨single_mem_hakenNormalCone tri0, fun i hi => ?_⟩, ?_⟩
  · have hi' : i ≠ tri0 := by
      rintro rfl; revert hi; decide
    simp [hi']
  · simp

/-- Sanity (non-example): twice the triangle coordinate vector lies in `𝒩_Z` but not in `P_Z`:
its coordinates sum to `2`, off the hyperplane `x₁ + ⋯ + x_k = 1`. -/
theorem two_tri0_not_mem_solutionPolytope :
    (2 : ℝ) • Pi.single (M := fun _ => ℝ) tri0 1 ∉ solutionPolytope oneTet {quad02, quad03} := by
  rintro ⟨-, h⟩
  simp only [Pi.smul_apply] at h
  rw [← Finset.smul_sum] at h
  simp at h

/-- A nonzero vector `w` of the Haken normal cone spans an extremal ray when every vector of
the cone that vanishes where `w` vanishes is a multiple of `w`. -/
theorem isExtremalRay_of_support {V : Type*} [DecidableEq V] (𝒯 : Finset (Finset V))
    (w : NormalIndex 𝒯 → ℝ) (hw : w ∈ hakenNormalCone 𝒯) (hw0 : w ≠ 0)
    (h : ∀ x ∈ hakenNormalCone 𝒯, (∀ j, w j = 0 → x j = 0) → ∃ c : ℝ, x = c • w) :
    IsExtremalRay (hakenNormalCone 𝒯) (PointedCone.hull ℝ {w}) := by
  refine ⟨⟨w, hw0, rfl⟩, ⟨?_, ?_⟩⟩
  · rw [PointedCone.hull, Submodule.span_le, Set.singleton_subset_iff]; exact hw
  · intro x y a hx hy ha hxy
    rw [PointedCone.hull, Submodule.mem_span_singleton] at hxy ⊢
    obtain ⟨b, hb⟩ := hxy
    obtain ⟨c, rfl⟩ := h x hx fun j hj => by
      have e := congrFun hb j
      change (b : ℝ) * w j = a * x j + y j at e
      rw [hj, mul_zero] at e
      have hxj : 0 ≤ x j := hx.1 j
      have hyj : 0 ≤ y j := hy.1 j
      have hax : a * x j = 0 := by nlinarith [mul_nonneg ha.le hxj]
      rcases mul_eq_zero.1 hax with h' | h'
      · exact absurd h' ha.ne'
      · exact h'
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra hc
      exact hw0 (funext fun i => by_contra fun hi => hc ⟨i, hi⟩)
    have hwj : 0 < w j := lt_of_le_of_ne (hw.1 j) (Ne.symm hj)
    have hc : 0 ≤ c := by
      have hxj : 0 ≤ (c • w) j := hx.1 j
      change 0 ≤ c * w j at hxj
      by_contra hneg
      have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hwj
      linarith
    exact ⟨⟨c, hc⟩, rfl⟩

/-- The number of arcs cutting off a corner, when exactly two disk types `p`, `q` of the
tetrahedron cut it off. -/
theorem arcCount_eq_pair {V : Type*} [DecidableEq V] (𝒯 : Finset (Finset V))
    (x : NormalIndex 𝒯 → ℝ) (T : 𝒯) (F : Finset V) (w : V)
    (p q : PLManifold.DiskType (T : Finset V)) (hpq : p ≠ q)
    (h : Finset.univ.filter (fun d : PLManifold.DiskType (T : Finset V) => CutsCorner d.1 F w) =
      {p, q}) :
    arcCount 𝒯 x T F w = x ⟨T, p⟩ + x ⟨T, q⟩ := by
  unfold arcCount
  rw [h, Finset.sum_pair hpq]

/-- Two normal coordinates with the same tetrahedron and the same disk type are equal. -/
theorem eq_of_vals {V : Type*} [DecidableEq V] {𝒯 : Finset (Finset V)} {i k : NormalIndex 𝒯}
    (h1 : i.1.1 = k.1.1) (h2 : i.2.1 = k.2.1) : i = k := by
  obtain ⟨⟨T, hT⟩, ⟨p, hp⟩⟩ := i
  obtain ⟨⟨T', hT'⟩, ⟨q, hq⟩⟩ := k
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- Three tetrahedra around the edge `{0, 1}`: `{0, 1, 2, 3}`, `{0, 1, 2, 4}`, `{0, 1, 3, 4}`,
each two with a common face. -/
abbrev ringTets : Finset (Finset (Fin 5)) := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}}

/-- The tetrahedron `{0, 1, 2, 3}` of `ringTets`. -/
abbrev rT1 : ringTets := ⟨{0, 1, 2, 3}, by decide⟩

/-- The tetrahedron `{0, 1, 2, 4}` of `ringTets`. -/
abbrev rT2 : ringTets := ⟨{0, 1, 2, 4}, by decide⟩

/-- The tetrahedron `{0, 1, 3, 4}` of `ringTets`. -/
abbrev rT3 : ringTets := ⟨{0, 1, 3, 4}, by decide⟩

/-- The two quadrilaterals of each tetrahedron of `ringTets` that separate `0` from `1`. -/
abbrev ringList : List (Finset (Fin 5) × Sym2 (Finset (Fin 5))) :=
  [({0, 1, 2, 3}, s({0, 2}, {1, 3})), ({0, 1, 2, 3}, s({0, 3}, {1, 2})),
    ({0, 1, 2, 4}, s({0, 2}, {1, 4})), ({0, 1, 2, 4}, s({0, 4}, {1, 2})),
    ({0, 1, 3, 4}, s({0, 3}, {1, 4})), ({0, 1, 3, 4}, s({0, 4}, {1, 3}))]

/-- Integral normal coordinates on `ringTets`: one disk of each listed type. -/
def ringCoords (L : List (Finset (Fin 5) × Sym2 (Finset (Fin 5)))) :
    NormalIndex ringTets → ℤ :=
  fun i => if ((i.1 : Finset (Fin 5)), i.2.1) ∈ L then 1 else 0

/-- Sanity: the six quadrilaterals satisfy the matching conditions. -/
theorem isMatching_ring : IsMatching ringTets (ringCoords ringList) := by
  unfold IsMatching; decide

/-- Sanity (non-example): the six quadrilaterals break the quadrilateral conditions. -/
theorem not_quad_ring : ¬ SatisfiesQuadConditions ringTets (ringCoords ringList) := by
  intro h
  have := h rT1 ⟨s({0, 2}, {1, 3}), by decide⟩ ⟨s({0, 3}, {1, 2}), by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- The real vector of the six quadrilaterals. -/
abbrev ringVec : NormalIndex ringTets → ℝ := fun i => ((ringCoords ringList i : ℤ) : ℝ)

/-- Sanity: the six quadrilaterals lie in the Haken normal cone of `ringTets`. -/
theorem ringVec_mem : ringVec ∈ hakenNormalCone ringTets := by
  refine (mem_hakenNormalCone _ _).2 ⟨fun i => ?_, IsMatching.map _ (Int.castAddHom ℝ)
    isMatching_ring⟩
  simp only [ringVec, ringCoords]
  split_ifs <;> norm_num

/-- Sanity: the six quadrilaterals span an extremal ray of the Haken normal cone of `ringTets`:
the matching equations force the six coordinates to be equal. A matching equation binds here,
unlike on the orthant of one tetrahedron. -/
theorem isExtremalRay_ring :
    IsExtremalRay (hakenNormalCone ringTets) (PointedCone.hull ℝ {ringVec}) := by
  refine isExtremalRay_of_support _ _ ringVec_mem ?_ ?_
  · intro h
    have e := congrFun h ⟨rT1, ⟨s({0, 2}, {1, 3}), by decide⟩⟩
    have h1 : ringCoords ringList ⟨rT1, ⟨s({0, 2}, {1, 3}), by decide⟩⟩ = 1 := by decide
    change ((ringCoords ringList ⟨rT1, ⟨s({0, 2}, {1, 3}), by decide⟩⟩ : ℤ) : ℝ) = 0 at e
    rw [h1] at e
    norm_num at e
  · intro x hx hsupp
    have z : ∀ j, ringCoords ringList j = 0 → x j = 0 := fun j hj =>
      hsupp j (by change ((ringCoords ringList j : ℤ) : ℝ) = 0; rw [hj]; simp)
    have hm := ((mem_hakenNormalCone _ _).1 hx).2
    have t1 := z ⟨rT1, ⟨s({0}, {1, 2, 3}), by decide⟩⟩ (by decide)
    have t2 := z ⟨rT1, ⟨s({1}, {0, 2, 3}), by decide⟩⟩ (by decide)
    have t3 := z ⟨rT2, ⟨s({0}, {1, 2, 4}), by decide⟩⟩ (by decide)
    have t4 := z ⟨rT2, ⟨s({1}, {0, 2, 4}), by decide⟩⟩ (by decide)
    have t5 := z ⟨rT3, ⟨s({0}, {1, 3, 4}), by decide⟩⟩ (by decide)
    have t6 := z ⟨rT3, ⟨s({1}, {0, 3, 4}), by decide⟩⟩ (by decide)
    have E1 := hm rT1 rT2 {0, 1, 2} (by decide) (by decide) (by decide) 0 (by decide)
    rw [arcCount_eq_pair _ x rT1 {0, 1, 2} 0 ⟨s({0}, {1, 2, 3}), by decide⟩
        ⟨s({0, 3}, {1, 2}), by decide⟩ (by decide) (by decide),
      arcCount_eq_pair _ x rT2 {0, 1, 2} 0 ⟨s({0}, {1, 2, 4}), by decide⟩
        ⟨s({0, 4}, {1, 2}), by decide⟩ (by decide) (by decide)] at E1
    have E2 := hm rT1 rT2 {0, 1, 2} (by decide) (by decide) (by decide) 1 (by decide)
    rw [arcCount_eq_pair _ x rT1 {0, 1, 2} 1 ⟨s({1}, {0, 2, 3}), by decide⟩
        ⟨s({0, 2}, {1, 3}), by decide⟩ (by decide) (by decide),
      arcCount_eq_pair _ x rT2 {0, 1, 2} 1 ⟨s({1}, {0, 2, 4}), by decide⟩
        ⟨s({0, 2}, {1, 4}), by decide⟩ (by decide) (by decide)] at E2
    have E3 := hm rT1 rT3 {0, 1, 3} (by decide) (by decide) (by decide) 0 (by decide)
    rw [arcCount_eq_pair _ x rT1 {0, 1, 3} 0 ⟨s({0}, {1, 2, 3}), by decide⟩
        ⟨s({0, 2}, {1, 3}), by decide⟩ (by decide) (by decide),
      arcCount_eq_pair _ x rT3 {0, 1, 3} 0 ⟨s({0}, {1, 3, 4}), by decide⟩
        ⟨s({0, 4}, {1, 3}), by decide⟩ (by decide) (by decide)] at E3
    have E4 := hm rT1 rT3 {0, 1, 3} (by decide) (by decide) (by decide) 1 (by decide)
    rw [arcCount_eq_pair _ x rT1 {0, 1, 3} 1 ⟨s({1}, {0, 2, 3}), by decide⟩
        ⟨s({0, 3}, {1, 2}), by decide⟩ (by decide) (by decide),
      arcCount_eq_pair _ x rT3 {0, 1, 3} 1 ⟨s({1}, {0, 3, 4}), by decide⟩
        ⟨s({0, 3}, {1, 4}), by decide⟩ (by decide) (by decide)] at E4
    have E5 := hm rT2 rT3 {0, 1, 4} (by decide) (by decide) (by decide) 0 (by decide)
    rw [arcCount_eq_pair _ x rT2 {0, 1, 4} 0 ⟨s({0}, {1, 2, 4}), by decide⟩
        ⟨s({0, 2}, {1, 4}), by decide⟩ (by decide) (by decide),
      arcCount_eq_pair _ x rT3 {0, 1, 4} 0 ⟨s({0}, {1, 3, 4}), by decide⟩
        ⟨s({0, 3}, {1, 4}), by decide⟩ (by decide) (by decide)] at E5
    have E6 := hm rT2 rT3 {0, 1, 4} (by decide) (by decide) (by decide) 1 (by decide)
    rw [arcCount_eq_pair _ x rT2 {0, 1, 4} 1 ⟨s({1}, {0, 2, 4}), by decide⟩
        ⟨s({0, 4}, {1, 2}), by decide⟩ (by decide) (by decide),
      arcCount_eq_pair _ x rT3 {0, 1, 4} 1 ⟨s({1}, {0, 3, 4}), by decide⟩
        ⟨s({0, 4}, {1, 3}), by decide⟩ (by decide) (by decide)] at E6
    refine ⟨x ⟨rT1, ⟨s({0, 2}, {1, 3}), by decide⟩⟩, funext fun j => ?_⟩
    change x j = x ⟨rT1, ⟨s({0, 2}, {1, 3}), by decide⟩⟩ * ((ringCoords ringList j : ℤ) : ℝ)
    by_cases hj : ringCoords ringList j = 0
    · rw [z j hj, hj]; simp
    · have hmem : ((j.1 : Finset (Fin 5)), j.2.1) ∈ ringList := by
        by_contra hc; exact hj (if_neg hc)
      rw [show ringCoords ringList j = 1 from if_pos hmem, Int.cast_one, mul_one]
      simp only [ringList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [eq_of_vals (k := ⟨rT1, ⟨s({0, 2}, {1, 3}), by decide⟩⟩) h1 h2]
      · rw [eq_of_vals (k := ⟨rT1, ⟨s({0, 3}, {1, 2}), by decide⟩⟩) h1 h2]; linarith
      · rw [eq_of_vals (k := ⟨rT2, ⟨s({0, 2}, {1, 4}), by decide⟩⟩) h1 h2]; linarith
      · rw [eq_of_vals (k := ⟨rT2, ⟨s({0, 4}, {1, 2}), by decide⟩⟩) h1 h2]; linarith
      · rw [eq_of_vals (k := ⟨rT3, ⟨s({0, 3}, {1, 4}), by decide⟩⟩) h1 h2]; linarith
      · rw [eq_of_vals (k := ⟨rT3, ⟨s({0, 4}, {1, 3}), by decide⟩⟩) h1 h2]; linarith

/-- Sanity: the quadrilateral clause of `IsVertexSolution` bites: the six quadrilaterals lie on
an extremal ray of the Haken normal cone of `ringTets`, yet they are no vertex solution, for they
break the quadrilateral conditions. Reading "vertex solution" as merely lying on an extremal ray
of the Haken normal cone fails here. -/
theorem ring_on_extremalRay_not_isVertexSolution :
    (∃ R, IsExtremalRay (hakenNormalCone ringTets) R ∧ ringVec ∈ R) ∧
      ¬ IsVertexSolution ringTets (ringCoords ringList) :=
  ⟨⟨_, isExtremalRay_ring, Submodule.subset_span rfl⟩, fun h => not_quad_ring h.1⟩

end HakenConeChecks

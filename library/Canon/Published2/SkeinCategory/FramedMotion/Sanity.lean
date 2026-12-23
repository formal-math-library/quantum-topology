import Canon.Braid.PlaneBraid
import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.SkeinWeight
import Canon.Lemmas.RibbonGraph.Surface.Traced
import Canon.Published2.SkeinCategory.FramedMotion
import Canon.RibbonGraph.Surface.Traced

/-!
# Tests for framed braids in a surface and their ribbon tangles

* Examples in the plane: two points that change places by half a turn; one point that stands still
  while its framing makes a full turn.
* Two points that change places along a line would meet, so this is no framed braid.
* Without its framings a framed braid of the plane whose ends are at the standard points is a
  geometric braid.
* The diagram has one ribbon for each point and no coupon; the object at a time consists of the
  points at that time.
* An isotopy of embeddings of a surface in itself moves the points of an object; the tangle of this
  framed braid is the traced tangle `RibbonGraphB.SkeinCat.traced`.
* A framed braid that stands still gives the identity; the numbering of the strands does not matter
  for the tangle; and with coefficients in graded lines over the field with two elements the tangle
  of a framed braid is not zero.
-/

namespace Published2.SkeinCategory.FramedMotionSanity

open Bundle CategoryTheory MonoidalCategory RibbonGraphB Set TopologicalSpace
open CategoryTheory.SphericalStructureSanity
open scoped ContDiff Manifold Topology

universe w v u

/-! ### The plane -/

/-- The sign of the first or second of two opposite points. -/
def side (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The sign distinguishes the two points. -/
theorem side_injective : Function.Injective side := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [side] at h

/-- Two points of the plane change places by half a turn around the origin, with a constant
framing: the elementary braid on two strands. -/
noncomputable def exchange : FramedMotion (⊤ : Opens (ℝ × ℝ)) 2 where
  point i t := ⟨(side i * Real.cos (Real.pi * SkeinCat.traced.time t),
    side i * Real.sin (Real.pi * SkeinCat.traced.time t)), ((1, 0) : ℝ × ℝ)⟩
  contMDiff_point i := contMDiff_tangent_plane_iff.2
    ⟨(contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul
      SkeinCat.traced.contDiff_time))).prodMk (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul SkeinCat.traced.contDiff_time))), contDiff_const⟩
  proj_mem _ _ _ := Opens.mem_top _
  proj_injective t _ i j h := by
    refine side_injective ?_
    have h1 : side i * Real.cos (Real.pi * SkeinCat.traced.time t) =
      side j * Real.cos (Real.pi * SkeinCat.traced.time t) := congrArg Prod.fst h
    have h2 : side i * Real.sin (Real.pi * SkeinCat.traced.time t) =
      side j * Real.sin (Real.pi * SkeinCat.traced.time t) := congrArg Prod.snd h
    linear_combination Real.cos (Real.pi * SkeinCat.traced.time t) * h1 +
      Real.sin (Real.pi * SkeinCat.traced.time t) * h2 -
      (side i - side j) * Real.cos_sq_add_sin_sq (Real.pi * SkeinCat.traced.time t)
  framing_ne_zero _ _ _ h := one_ne_zero (congrArg Prod.fst h)
  eventually_eq_start i := by
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
      with t ht
    rw [SkeinCat.traced.time_of_near_bottom ht.le, SkeinCat.traced.time_zero]
  eventually_eq_end i := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (show (3 / 4 : ℝ) < 1 by norm_num))]
      with t ht
    rw [SkeinCat.traced.time_of_near_top ht.le, SkeinCat.traced.time_one]

/-- By half a turn each point comes to the place where the other one was. -/
theorem exchange_ends (i : Fin 2) :
    exchange.point i 1 = exchange.point (Equiv.swap 0 1 i) 0 := by
  have h (j : Fin 2) : side (Equiv.swap 0 1 j) = -side j := by
    fin_cases j <;> simp [side]
  refine congrArg (fun p : ℝ × ℝ => (⟨p, ((1, 0) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
    (Prod.ext ?_ ?_)
  · simp [h, SkeinCat.traced.time_one, SkeinCat.traced.time_zero]
  · simp [SkeinCat.traced.time_one, SkeinCat.traced.time_zero]

/-- Two points can change places, each with its framing. -/
theorem exists_exchange : ∃ β : FramedMotion (⊤ : Opens (ℝ × ℝ)) 2,
    ∀ i, β.point i 1 = β.point (Equiv.swap 0 1 i) 0 :=
  ⟨exchange, exchange_ends⟩

/-- A point of the plane stands still while its framing makes a full turn. -/
noncomputable def turn : FramedMotion (⊤ : Opens (ℝ × ℝ)) 1 where
  point _ t := ⟨((0, 0) : ℝ × ℝ), ((Real.cos (2 * Real.pi * SkeinCat.traced.time t),
    Real.sin (2 * Real.pi * SkeinCat.traced.time t)) : ℝ × ℝ)⟩
  contMDiff_point _ := contMDiff_tangent_plane_iff.2 ⟨contDiff_const,
    (Real.contDiff_cos.comp (contDiff_const.mul SkeinCat.traced.contDiff_time)).prodMk
      (Real.contDiff_sin.comp (contDiff_const.mul SkeinCat.traced.contDiff_time))⟩
  proj_mem _ _ _ := Opens.mem_top _
  proj_injective _ _ := Function.injective_of_subsingleton _
  framing_ne_zero _ t _ h := by
    have h1 : Real.cos (2 * Real.pi * SkeinCat.traced.time t) = 0 := congrArg Prod.fst h
    have h2 : Real.sin (2 * Real.pi * SkeinCat.traced.time t) = 0 := congrArg Prod.snd h
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * SkeinCat.traced.time t)
    rw [h1, h2] at this
    norm_num at this
  eventually_eq_start i := by
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
      with t ht
    rw [SkeinCat.traced.time_of_near_bottom ht.le, SkeinCat.traced.time_zero]
  eventually_eq_end i := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (show (3 / 4 : ℝ) < 1 by norm_num))]
      with t ht
    rw [SkeinCat.traced.time_of_near_top ht.le, SkeinCat.traced.time_one]

/-- After a full turn the framing is again the framing of the beginning. -/
theorem turn_ends : turn.point 0 1 = turn.point 0 0 := by
  refine congrArg (fun v : ℝ × ℝ => (⟨((0, 0) : ℝ × ℝ), v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
    (Prod.ext ?_ ?_)
  · simp [SkeinCat.traced.time_one, SkeinCat.traced.time_zero]
  · simp [SkeinCat.traced.time_one, SkeinCat.traced.time_zero]

/-- Two points that change places along the line between them meet: they form no framed braid. -/
theorem not_exists_straight_exchange : ¬ ∃ β : FramedMotion (⊤ : Opens (ℝ × ℝ)) 2, ∀ i t,
    (β.point i t).proj = (side i * (1 - 2 * SkeinCat.traced.time t), 0) := by
  rintro ⟨β, h⟩
  have hsub := intermediate_value_Icc (zero_le_one' ℝ)
    SkeinCat.traced.contDiff_time.continuous.continuousOn
  rw [SkeinCat.traced.time_zero, SkeinCat.traced.time_one] at hsub
  obtain ⟨t, ht, h2⟩ := hsub (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have := β.proj_injective t ht (a₁ := 0) (a₂ := 1) (by simp [h, h2])
  simp at this

/-- Without its framings a framed braid of the plane that begins and ends at the points
`(1, 0), …, (n, 0)` is a geometric braid. -/
theorem isStrandFamily {n : ℕ} (β : FramedMotion (⊤ : Opens (ℝ × ℝ)) n)
    (h₀ : range (fun i => (β.point i 0).proj) = range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ)))
    (h₁ : range (fun i => (β.point i 1).proj) = range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ))) :
    Braid.IsStrandFamily fun i (t : unitInterval) =>
      Complex.equivRealProd.symm (β.point i t).proj := by
  have key (t : ℝ) (h : range (fun i => (β.point i t).proj) =
      range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ))) :
      range (fun i => Complex.equivRealProd.symm (β.point i t).proj) = Braid.braidEnds n := by
    have := congrArg (Complex.equivRealProd.symm '' ·) h
    simp only [← range_comp] at this
    refine this.trans (congrArg range (funext fun j => ?_))
    apply Complex.ext <;> simp
  refine ⟨fun i => ?_, fun t i j h => ?_, by simpa using key 0 h₀, by simpa using key 1 h₁⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (((contMDiff_proj (TangentSpace 𝓘(ℝ, ℝ × ℝ))).comp (β.contMDiff_point i)).continuous.comp
        continuous_subtype_val)
  · exact β.proj_injective t t.2 (Complex.equivRealProd.symm.injective h)

/-! ### The diagram -/

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  {V : Opens N} {n : ℕ} (β : FramedMotion V n) {C : Type u} (X : Fin n → C) (d : Fin n → Bool)

/-- The object at the time `t` consists of the framed points at this time, with their colours and
directions. -/
theorem mem_object {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool) :
    a ∈ (β.object X d t ht).pts ↔ ∃ i, β.point i t = a.1 ∧ X i = a.2.1 ∧ d i = a.2.2 := by
  simp [FramedMotion.object, Prod.ext_iff]

/-- If two points of the plane change places by half a turn, then their colours and directions do so
too. -/
theorem object_exchange (X : Fin 2 → C) (d : Fin 2 → Bool) :
    exchange.object X d 1 (right_mem_Icc.2 zero_le_one) =
      exchange.object (X ∘ Equiv.swap 0 1) (d ∘ Equiv.swap 0 1) 0
        (left_mem_Icc.2 zero_le_one) := by
  refine SurfaceBoundary.ext_pts (Subset.antisymm ?_ ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨Equiv.swap 0 1 i, by simp [exchange_ends]⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨Equiv.swap 0 1 i, by simp [exchange_ends]⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsOrientedAtlas N]

/-- The diagram has one ribbon for each point and no coupon. At the height `s` the ribbon is over
the place of the point at the time `s`, framed by its framing, which is horizontal. -/
theorem diagram_values (i : Fin n) (s : ℝ) :
    (β.diagram X d).graph.ribbons = n ∧ (β.diagram X d).graph.coupons = 0 ∧
      (β.diagram X d).colouring.ribbon i = X i ∧ (β.diagram X d).graph.dir i = d i ∧
      (β.diagram X d).strand i s = ((β.point i s).proj, s) ∧
      (β.diagram X d).framing i s =
        (((β.point i s).snd : ℝ × ℝ).1, ((β.point i s).snd : ℝ × ℝ).2, 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The figure of a framed braid that stands still is that of the vertical ribbons. -/
theorem figure_diagram_of_still (h : ∀ i t, β.point i t = β.point i 0) :
    (β.diagram X d).figure = (β.object X d 0 (left_mem_Icc.2 zero_le_one)).cylinder := by
  have hγ (i : Fin n) : (β.diagram X d).strand i = fun s => ((β.point i 0).proj, s) :=
    funext fun s => congrArg (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) N => (ξ.proj, s)) (h i s)
  have hν (i : Fin n) (s : ℝ) : (β.diagram X d).framing i s =
      (((β.point i 0).snd : ℝ × ℝ).1, ((β.point i 0).snd : ℝ × ℝ).2, 0) :=
    congrArg (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) N =>
      (((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) : ℝ × ℝ × ℝ)) (h i s)
  have e (i : Fin n) (s : ℝ) : spaceDeriv ((β.diagram X d).strand i) s 1 = (0, 0, 1) := by
    rw [hγ]
    unfold spaceDeriv
    rw [mfderiv_const]
    exact Prod.ext rfl (Prod.ext rfl (by simp))
  have key (i : Fin n) (s a b c : ℝ) :
      ((β.diagram X d).strand i s, (a * outward (d i)) • spaceDeriv ((β.diagram X d).strand i) s 1,
        b • (β.diagram X d).framing i s + c • spaceDeriv ((β.diagram X d).strand i) s 1, X i) =
      (((β.point i 0).proj, s), (0, 0, a * outward (d i)),
        (b * ((β.point i 0).snd : ℝ × ℝ).1, b * ((β.point i 0).snd : ℝ × ℝ).2, c), X i) := by
    rw [e, hν, hγ]
    simp
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (@range_eq_empty _ _ Fin.isEmpty _)
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, s, hs, a, ha, b, hb, c, key i s a b c⟩
  · rintro ⟨_, ⟨i, rfl⟩, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨i, s, hs, a, ha, b, hb, c, (key i s a b c).symm⟩

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The ribbon tangle of a framed braid that stands still is the identity. -/
theorem tangle_of_still (h : ∀ i t, β.point i t = β.point i 0) :
    HEq (β.tangle X d k θ)
      (𝟙 (SkeinCat.obj k θ (β.object X d 0 (left_mem_Icc.2 zero_le_one)))) := by
  have key {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} (hAB : B = A) (T : SurfaceDiagram V A B)
      (hT : T.figure = A.cylinder) : HEq (SkeinCat.homMk k θ T) (𝟙 (SkeinCat.obj k θ A)) := by
    subst hAB
    exact heq_of_eq (SkeinCat.homMk_eq_id k θ hT)
  refine key (SurfaceBoundary.ext_pts ?_) _ (figure_diagram_of_still β X d h)
  exact congrArg range (funext fun i => by rw [h i 1])

/-- A framed braid with its strands numbered otherwise. -/
def renumber (e : Equiv.Perm (Fin n)) : FramedMotion V n where
  point i := β.point (e i)
  contMDiff_point i := β.contMDiff_point (e i)
  proj_mem i := β.proj_mem (e i)
  proj_injective t ht := (β.proj_injective t ht).comp e.injective
  framing_ne_zero i := β.framing_ne_zero (e i)
  eventually_eq_start i := β.eventually_eq_start (e i)
  eventually_eq_end i := β.eventually_eq_end (e i)

/-- The ribbon tangle of a framed braid does not depend on the numbering of its strands. -/
theorem tangle_renumber [T2Space N] (e : Equiv.Perm (Fin n)) :
    HEq ((renumber β e).tangle (X ∘ e) (d ∘ e) k θ) (β.tangle X d k θ) := by
  have key {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} (hA : A = A') (hB : B = B')
      (T : SurfaceDiagram V A B) (T' : SurfaceDiagram V A' B') (h : T'.figure = T.figure) :
      HEq (SkeinCat.homMk k θ T) (SkeinCat.homMk k θ T') := by
    subst hA hB
    exact heq_of_eq (SkeinCat.homMk_eq_of_figure_eq k θ h)
  have hpts (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (renumber β e).object (X ∘ e) (d ∘ e) t ht = β.object X d t ht :=
    SurfaceBoundary.ext_pts (e.surjective.range_comp fun i => (β.point i t, X i, d i))
  refine key (hpts _ _) (hpts _ _) _ _ (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_)
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, s, hs, a, ha, b, hb, c, rfl⟩
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨e i, s, hs, a, ha, b, hb, c, rfl⟩
  · exact (@range_eq_empty _ _ Fin.isEmpty _).trans (@range_eq_empty _ _ Fin.isEmpty _).symm

/-- The framed braid that an isotopy `σ` of embeddings of the surface `V` in itself traces out on
the points of an object. -/
noncomputable def ofIsotopy {σ : ℝ → N → N}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × N => σ z.1 z.2)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ V, σ t p ∈ V) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) V)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ V,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p))
    (m : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C) : FramedMotion V (Nat.card m.pts) where
  point i t := tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ (SkeinCat.traced.time t)) (m.enum i).1.1
  contMDiff_point i := SkeinCat.contMDiff_tangent_of_family hσ SkeinCat.traced.contDiff_time _
  proj_mem i t _ := hV _ (SkeinCat.traced.time_mem_Icc t) _ (m.mem_surface _ (m.enum i).2)
  proj_injective t _ i j h := m.enum.injective (Subtype.ext (m.position_injective _ (m.enum i).2 _
    (m.enum j).2 (hinj _ (SkeinCat.traced.time_mem_Icc t) (m.mem_surface _ (m.enum i).2)
      (m.mem_surface _ (m.enum j).2) h)))
  framing_ne_zero i t _ := (map_ne_zero_iff _ (hd _ (SkeinCat.traced.time_mem_Icc t) _
    (m.mem_surface _ (m.enum i).2))).2 (m.framing_ne_zero _ (m.enum i).2)
  eventually_eq_start i := by
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
      with t ht
    rw [SkeinCat.traced.time_of_near_bottom ht.le, SkeinCat.traced.time_zero]
  eventually_eq_end i := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (show (3 / 4 : ℝ) < 1 by norm_num))]
      with t ht
    rw [SkeinCat.traced.time_of_near_top ht.le, SkeinCat.traced.time_one]

/-- For an isotopy of embeddings of a surface in itself the ribbon tangle of the framed braid is the
traced tangle of the library. -/
theorem tangle_ofIsotopy {σ : ℝ → N → N}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × N => σ z.1 z.2)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ V, σ t p ∈ V) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) V)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ V,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p))
    (m : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C) :
    HEq ((ofIsotopy hσ hV hinj hd m).tangle (fun i => (m.enum i).1.2.1) (fun i => (m.enum i).1.2.2)
      k θ) (SkeinCat.traced k θ σ hσ hV hinj hd m) := by
  have e {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : SkeinCat.traced.time s = t) : (ofIsotopy hσ hV hinj hd m).object
        (fun i => (m.enum i).1.2.1) (fun i => (m.enum i).1.2.2) s hs =
      m.map (σ t) V (hV t ht) (hinj t ht) (hd t ht) := by
    subst h
    refine SurfaceBoundary.ext_pts (Subset.antisymm ?_ ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨(m.enum i).1, (m.enum i).2, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨m.enum.symm ⟨a, ha⟩, congrArg (fun b : m.pts =>
        (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ (SkeinCat.traced.time s)) b.1.1, b.1.2))
          (m.enum.apply_symm_apply ⟨a, ha⟩)⟩
  have h₀ := e (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) SkeinCat.traced.time_zero
  have h₁ := e (right_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    SkeinCat.traced.time_one
  exact SkeinCat.homMk_heq k θ h₀ h₁ (SurfaceDiagram.heq_of_data h₀ h₁ rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun c => c.elim0)))

/-- With coefficients in the lines graded by a commutative group, over the field with two elements,
the ribbon tangle of a framed braid is not zero. -/
theorem tangle_ne_zero {G : Type} [CommGroup G] (ϑ : 𝟭 (Ln (ZMod 2) G) ≅ 𝟭 (Ln (ZMod 2) G))
    (X : Fin n → Ln (ZMod 2) G) : β.tangle X d (ZMod 2) ϑ ≠ 0 :=
  SkeinCat.homMk_ne_zero_of_weight ϑ _ (SurfaceDiagram.weight_eq_one_of_coupons _ rfl)

/-- The ribbon of one point of the plane, coloured by the unit line over the field with two
elements, is not zero. -/
theorem exists_tangle_ne_zero : ∃ β : FramedMotion (⊤ : Opens (ℝ × ℝ)) 1,
    β.tangle (fun _ => 𝟙_ (Ln (ZMod 2) PUnit)) (fun _ => true) (ZMod 2) (Iso.refl _) ≠ 0 :=
  ⟨turn, tangle_ne_zero turn _ (Iso.refl _) _⟩

/-- Example. The object of one point that goes upwards. -/
theorem object_upward (β : FramedMotion (⊤ : Opens (ℝ × ℝ)) 1) :
    (β.object (fun _ => ()) (fun _ => true) 0 (left_mem_Icc.2 zero_le_one)).pts =
      {(β.point 0 0, (), true)} := by
  ext
  simp [FramedMotion.object, eq_comm]

end Published2.SkeinCategory.FramedMotionSanity

/-
Checks on labelled configurations.
-/
import Canon.Lemmas.Links2.SmoothSimplex
import Canon.Published2.LabelledConfiguration
import Canon.Topology.ConfigurationSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Labelled configurations: checks

The vertices are the points of the space of labelled configurations.  In the plane two points can
change places by a half turn, which is a loop when they have the same label; on the line, or when
they are in different boxes, they cannot.
-/

namespace Published2.LabelledConfigurationTest

open CategoryTheory Simplicial Published2.LabelledConfiguration
open scoped Manifold ContDiff

variable {X : SSet.{0}} {d : ℕ}

/-- A point that stands still, with its label. -/
private noncomputable def still (v : Fin d → ℝ) (x : X _⦋0⦌) :
    MovingPoint X (fun _ : Fin d => 1) 0 :=
  ⟨SmoothSimplex.Simplex.const _ 0 v, x, 0⟩

private theorem eq_vertex (s : stdSimplex ℝ (Fin (0 + 1))) : s = stdSimplex.vertex 0 :=
  @Subsingleton.elim _ (inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))) _ _

private theorem still_eq (p : MovingPoint X (fun _ : Fin d => 1) 0) :
    still (p.place.1 (stdSimplex.vertex 0)) p.label = p := by
  ext1
  · exact Subtype.ext (funext fun s => congrArg p.place.1 (eq_vertex s).symm)
  · rfl
  · exact Subsingleton.elim _ _

private theorem still_injective {v v' : Fin d → ℝ} {x x' : X _⦋0⦌} (h : still v x = still v' x') :
    v = v' ∧ x = x' :=
  ⟨congrFun (congrArg (fun p => p.place.1) h) (stdSimplex.vertex 0), congrArg MovingPoint.label h⟩

/-- With one box a labelled point is a point that moves and a label. -/
theorem bijective_place_label {q : ℕ} : Function.Bijective
    fun p : MovingPoint X (fun _ : Fin d => 1) q => (p.place, p.label) :=
  ⟨fun _ _ h => MovingPoint.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    (Subsingleton.elim _ _), fun x => ⟨⟨x.1, x.2, 0⟩, rfl⟩⟩

/-- With one box the vertices are the points of the space of labelled configurations: finite sets
of distinct points with labels. -/
theorem exists_vertexEquiv : ∃ e : LabeledConfigurationSpace (Fin d → ℝ) (X _⦋0⦌) ≃
    Simplex X (fun _ : Fin d => 1) 0, ∀ j x, (e (.mk j x)).points =
      Set.range fun i => ⟨SmoothSimplex.Simplex.const _ 0 (x.1.1 i), x.2 i, 0⟩ := by
  let F (j : ℕ) (x : TopCat.configurationSpace (Fin j) (Fin d → ℝ) × (Fin j → X _⦋0⦌)) :
      Simplex X (fun _ : Fin d => 1) 0 :=
    { points := Set.range fun i => still (x.1.1 i) (x.2 i)
      finite_points := Set.finite_range _
      place_ne := by
        rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ h s e
        exact h (congrArg (fun i => still (x.1.1 i) (x.2 i)) (x.1.2 e))
      place_lt := by
        rintro _ - _ - i h
        exact absurd h (by simp) }
  have hF : ∀ j x y, (∃ σ : Equiv.Perm (Fin j), y.1.1 = x.1.1 ∘ σ ∧ y.2 = x.2 ∘ σ) →
      F j x = F j y := by
    rintro j x y ⟨σ, h1, h2⟩
    refine Simplex.ext ?_
    show Set.range (fun i => still (x.1.1 i) (x.2 i)) = Set.range fun i => still (y.1.1 i) (y.2 i)
    rw [h1, h2]
    exact (σ.surjective.range_comp fun i => still (x.1.1 i) (x.2 i)).symm
  let G : LabeledConfigurationSpace (Fin d → ℝ) (X _⦋0⦌) → Simplex X (fun _ : Fin d => 1) 0 :=
    fun c => Quot.lift (F c.1) (hF c.1) c.2
  have hG : Function.Bijective G := by
    constructor
    · rintro ⟨j, x⟩ ⟨j', x'⟩ h
      induction x using Quot.ind with | _ x
      induction x' using Quot.ind with | _ x'
      have hr : (Set.range fun i => still (x.1.1 i) (x.2 i)) =
          Set.range fun i => still (x'.1.1 i) (x'.2 i) := congrArg Simplex.points h
      have hx : ∀ {j : ℕ} (x : TopCat.configurationSpace (Fin j) (Fin d → ℝ) × (Fin j → X _⦋0⦌)),
          Function.Injective fun i => still (x.1.1 i) (x.2 i) := fun x _ _ e =>
        x.1.2 (still_injective e).1
      let σ : Fin j' ≃ Fin j := (Equiv.ofInjective _ (hx x')).trans
        ((Equiv.setCongr hr.symm).trans (Equiv.ofInjective _ (hx x)).symm)
      obtain rfl : j' = j := by simpa using Fintype.card_congr σ
      have hσ : ∀ i, still (x.1.1 (σ i)) (x.2 (σ i)) = still (x'.1.1 i) (x'.2 i) := fun i =>
        congrArg Subtype.val ((Equiv.ofInjective _ (hx x)).apply_symm_apply _)
      exact congrArg (Sigma.mk j') (Quot.sound ⟨σ, funext fun i => (still_injective (hσ i)).1.symm,
        funext fun i => (still_injective (hσ i)).2.symm⟩)
    · intro c
      obtain ⟨n, ⟨e⟩⟩ := c.finite_points.to_subtype.exists_equiv_fin
      refine ⟨.mk n ⟨⟨fun i => (e.symm i).1.place.1 (stdSimplex.vertex 0), fun i i' h => ?_⟩,
        fun i => (e.symm i).1.label⟩, Simplex.ext ?_⟩
      · by_contra hi
        exact c.place_ne _ (e.symm i).2 _ (e.symm i').2
          (fun h => hi (e.symm.injective (Subtype.ext h))) _ h
      · show Set.range (fun i => still ((e.symm i).1.place.1 (stdSimplex.vertex 0))
          (e.symm i).1.label) = c.points
        simp_rw [still_eq]
        exact (e.symm.surjective.range_comp fun p : c.points => p.1).trans Subtype.range_coe
  exact ⟨Equiv.ofBijective G hG, fun j x => rfl⟩

/-- The path `t ↦ (a cos πt, a sin πt)` in the plane, over the standard 1-simplex. -/
private noncomputable def turn (a : ℝ) :
    SmoothSimplex.Simplex 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) 1 :=
  ⟨fun s => ![a * Real.cos (Real.pi * s.1 1), a * Real.sin (Real.pi * s.1 1)],
    SmoothSimplex.isSmoothOnSimplex_iff_exists_contDiff.2
      ⟨fun s => ![a * Real.cos (Real.pi * s 1), a * Real.sin (Real.pi * s 1)],
        contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop, fun _ => rfl⟩⟩

private theorem turn_ne (s : stdSimplex ℝ (Fin (1 + 1))) : (turn 1).1 s ≠ (turn (-1)).1 s := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [turn] at h0 h1
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * s.1 1)]

/-- Two points of the plane with the labels `x` and `y` can turn about each other by a half turn.
If the two labels are one label that does not change, then this is a loop of configurations. -/
theorem exists_halfTurn (x y : X _⦋1⦌) : ∃ c : Simplex X (fun _ : Fin 2 => 1) 1,
    c.points = {⟨turn 1, x, 0⟩, ⟨turn (-1), y, 0⟩} ∧
      (x = y → X.map (SimplexCategory.δ 0).op x = X.map (SimplexCategory.δ 1).op x →
        (space X fun _ : Fin 2 => 1).map (SimplexCategory.δ 0).op c =
          (space X fun _ : Fin 2 => 1).map (SimplexCategory.δ 1).op c) := by
  refine ⟨⟨{⟨turn 1, x, 0⟩, ⟨turn (-1), y, 0⟩}, Set.toFinite _, ?_, ?_⟩, rfl, ?_⟩
  · rintro p (rfl | rfl) p' (rfl | rfl) h s
    · exact absurd rfl h
    · exact turn_ne s
    · exact (turn_ne s).symm
    · exact absurd rfl h
  · intro p _ p' _ i h
    exact absurd h (by simp)
  · rintro rfl hx
    have e : ∀ a (f g : ⦋0⦌ ⟶ ⦋1⦌), f.toOrderHom 0 = 1 → g.toOrderHom 0 = 0 →
        X.map f.op x = X.map g.op x →
          MovingPoint.pull f ⟨turn a, x, fun _ => (0 : Fin 1)⟩ =
            MovingPoint.pull g ⟨turn (-a), x, fun _ => (0 : Fin 1)⟩ := by
      intro a f g hf hg hx
      ext1
      · refine Subtype.ext (funext fun s => ?_)
        rw [eq_vertex s]
        show (turn a).1 (stdSimplex.map _ _) = (turn (-a)).1 (stdSimplex.map _ _)
        rw [stdSimplex.map_vertex, stdSimplex.map_vertex]
        erw [hf, hg]
        simp [turn]
      · exact hx
      · rfl
    have h1 := e 1 (SimplexCategory.δ 0) (SimplexCategory.δ 1) rfl rfl hx
    have h2 := e (-1) (SimplexCategory.δ 0) (SimplexCategory.δ 1) rfl rfl hx
    rw [neg_neg] at h2
    refine Simplex.ext ?_
    show MovingPoint.pull (SimplexCategory.δ 0) '' _ = MovingPoint.pull (SimplexCategory.δ 1) '' _
    rw [Set.image_pair, Set.image_pair, Set.pair_comm]
    exact congrArg₂ (fun a b => ({a, b} : Set _)) h2 h1

/-- On the line two points do not change places. -/
theorem place_lt_place {k : Fin 1 → ℕ} (c : Simplex X k 1) {p p' : MovingPoint X k 1}
    (hp : p ∈ c.points) (hp' : p' ∈ c.points)
    (h : p.place.1 (stdSimplex.vertex 0) 0 < p'.place.1 (stdSimplex.vertex 0) 0) :
    p.place.1 (stdSimplex.vertex 1) 0 < p'.place.1 (stdSimplex.vertex 1) 0 := by
  have hc : ∀ p : MovingPoint X k 1, Continuous fun s => p.place.1 s 0 := fun p => by
    obtain ⟨g, hg, e⟩ := SmoothSimplex.isSmoothOnSimplex_iff_exists_contDiff.1 p.place.2
    simp_rw [← e]
    exact (continuous_apply 0).comp (hg.continuous.comp continuous_subtype_val)
  by_contra hl
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge ((hc p').sub (hc p)) (c := 0)
    ⟨stdSimplex.vertex 1, sub_nonpos.2 (not_lt.1 hl)⟩ ⟨stdSimplex.vertex 0, sub_nonneg.2 h.le⟩
  refine c.place_ne p hp p' hp' (fun e => h.ne (by rw [e])) s (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact (sub_eq_zero.1 hs).symm

/-- Two points of the plane that change places by a half turn lie in the same column. -/
theorem box_eq_box {k : Fin 2 → ℕ} (c : Simplex X k 1) {p p' : MovingPoint X k 1}
    (hp : p ∈ c.points) (hp' : p' ∈ c.points) (h : p.place = turn 1) (h' : p'.place = turn (-1)) :
    p.box 0 = p'.box 0 := by
  rcases lt_trichotomy (p.box 0) (p'.box 0) with hb | hb | hb
  · have h0 := c.place_lt p hp p' hp' 0 hb (stdSimplex.vertex 0)
    rw [h, h'] at h0
    norm_num [turn] at h0
  · exact hb
  · have h0 := c.place_lt p' hp' p hp 0 hb (stdSimplex.vertex 1)
    rw [h, h'] at h0
    norm_num [turn] at h0

/-- The face `0` of a path of configurations is its end: the places and the labels at the time
`1`. -/
theorem mem_points_face {k : Fin d → ℕ} (c : Simplex X k 1) {p : MovingPoint X k 1}
    (hp : p ∈ c.points) :
    ⟨SmoothSimplex.Simplex.const _ 0 (p.place.1 (stdSimplex.vertex 1)),
      X.map (SimplexCategory.δ 0).op p.label, p.box⟩ ∈
        ((space X k).map (SimplexCategory.δ 0).op c).points := by
  refine ⟨p, hp, MovingPoint.ext (Subtype.ext (funext fun s => ?_)) rfl rfl⟩
  rw [eq_vertex s]
  exact congrArg p.place.1 (stdSimplex.map_vertex _ _)

/-- The structure maps keep the number of points. -/
theorem ncard_pull {k : Fin d → ℕ} {q r : ℕ} (f : ⦋r⦌ ⟶ ⦋q⦌) (c : Simplex X k q) :
    (c.pull f).points.ncard = c.points.ncard := by
  refine Set.InjOn.ncard_image fun p hp p' hp' h => ?_
  by_contra hne
  exact c.place_ne p hp p' hp' hne (stdSimplex.map f.toOrderHom (stdSimplex.vertex 0))
    (congrArg (fun p => p.place.1 (stdSimplex.vertex 0)) h)

/-- Two points over each other in the plane lie in the same column. -/
theorem box_eq_box_of_eq {k : Fin 2 → ℕ} {q : ℕ} (c : Simplex X k q) {p p' : MovingPoint X k q}
    (hp : p ∈ c.points) (hp' : p' ∈ c.points) {s : stdSimplex ℝ (Fin (q + 1))}
    (h : p.place.1 s 0 = p'.place.1 s 0) : p.box 0 = p'.box 0 :=
  le_antisymm (not_lt.1 fun hb => (c.place_lt p' hp' p hp 0 hb s).ne' h)
    (not_lt.1 fun hb => (c.place_lt p hp p' hp' 0 hb s).ne h)

/-- Two points on the line, the first in the first box and the second in the second one. -/
theorem exists_sorted (x y : X _⦋0⦌) : ∃ c : Simplex X (fun _ : Fin 1 => 2) 0, c.points =
    {⟨SmoothSimplex.Simplex.const _ 0 0, x, 0⟩, ⟨SmoothSimplex.Simplex.const _ 0 1, y, 1⟩} := by
  refine ⟨⟨_, Set.toFinite _, ?_, ?_⟩, rfl⟩
  · rintro p (rfl | rfl) p' (rfl | rfl) h s
    · exact absurd rfl h
    · exact zero_ne_one
    · exact one_ne_zero
    · exact absurd rfl h
  · rintro p (rfl | rfl) p' (rfl | rfl) i h s
    · exact absurd h (lt_irrefl _)
    · exact zero_lt_one
    · exact absurd h (by simp)
    · exact absurd h (lt_irrefl _)

end Published2.LabelledConfigurationTest

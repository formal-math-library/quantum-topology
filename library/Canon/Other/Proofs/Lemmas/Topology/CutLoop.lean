import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeLoopDegree
import Mathlib.Topology.Piecewise

/-!
# Loops of the sphere cut off outside a closed set

A closed part `K` of the cube and a map of it to `ℝⁿ` that stays at distance at least `1/2` from
the origin on the frontier of `K` give a loop of the collapsed cube, constant outside `K`. A
homotopy of such maps gives a homotopy of loops, and a hyperplane on which the loop is constant
splits it into two.
-/

noncomputable section

open Set Metric unitInterval Topology.Homotopy

namespace Canon

namespace CubeLoop

open LinkHomology

variable {N : ℕ}

/-- A point of the cube as a point of `ℝⁿ`. -/
def cubeCoe (N : ℕ) : C(Fin N → I, Fin N → ℝ) :=
  ⟨fun y i => (y i : ℝ),
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)⟩

/-- Moving a point of the cube to the nearest one fixes it. -/
theorem toUnitCube_cubeCoe (y : Fin N → I) : toUnitCube N (cubeCoe N y) = y :=
  funext fun i => projIcc_val zero_le_one (y i)

/-- The collapse of the outside of the cube of radius `1/2` about the origin. -/
def collapseOutside (N : ℕ) : C(Fin N → ℝ, SphereWedge N Unit) :=
  ⟨fun v => SphereWedge.mk () (toUnitCube N fun i => v i + 1 / 2),
    (SphereWedge.continuous_mk ()).comp ((toUnitCube N).continuous.comp (by fun_prop))⟩

/-- Points at distance at least `1/2` from the origin go to the base point. -/
theorem collapseOutside_eq_base {v : Fin N → ℝ} (h : 1 / 2 ≤ ‖v‖) :
    collapseOutside N v = SphereWedge.base := by
  obtain ⟨i, hi⟩ : ∃ i, 1 / 2 ≤ |v i| := by
    by_contra hc
    push Not at hc
    exact absurd h (not_le.2 ((pi_norm_lt_iff (by norm_num)).2 hc))
  refine SphereWedge.mk_eq_base ⟨i, ?_⟩
  rcases le_abs.1 hi with h' | h'
  · exact .inr (projIcc_of_right_le zero_le_one (by linarith : (1 : ℝ) ≤ v i + 1 / 2))
  · exact .inl (projIcc_of_le_left zero_le_one (by linarith : v i + 1 / 2 ≤ 0))

/-- The part of the boundary of the cube in a closed part of it is in its frontier. -/
theorem mem_frontier_of_boundary {K : Set (Fin N → ℝ)} (hK : K ⊆ Icc 0 1) {y : Fin N → I}
    (hy : y ∈ Cube.boundary (Fin N)) (h : cubeCoe N y ∈ K) : cubeCoe N y ∈ frontier K := by
  refine ⟨subset_closure h, fun hi => ?_⟩
  obtain ⟨i, hi'⟩ := hy
  have hint := interior_mono hK hi
  rw [← Set.pi_univ_Icc, interior_pi_set finite_univ, mem_univ_pi] at hint
  have := hint i
  simp only [Pi.zero_apply, Pi.one_apply, interior_Icc, mem_Ioo] at this
  rcases hi' with e | e <;> simp [cubeCoe, e] at this

/-- A map of a closed part of the cube to `ℝⁿ` that is outside the collapsed ball on the
frontier. -/
structure CutData (N : ℕ) where
  /-- The closed set. -/
  support : Set (Fin N → ℝ)
  isClosed_support : IsClosed support
  subset_cube : support ⊆ Icc 0 1
  /-- The map. -/
  map : C(Fin N → ℝ, Fin N → ℝ)
  le_norm : ∀ y ∈ frontier support, 1 / 2 ≤ ‖map y‖

open scoped Classical in
/-- The loop of cut data. -/
def CutData.loop (d : CutData N) : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base :=
  ⟨⟨fun y => if cubeCoe N y ∈ d.support then collapseOutside N (d.map (cubeCoe N y))
      else SphereWedge.base,
    Continuous.if (fun y hy => collapseOutside_eq_base (d.le_norm _
        ((cubeCoe N).continuous.frontier_preimage_subset d.support hy)))
      ((map_continuous _).comp (d.map.continuous.comp (cubeCoe N).continuous)) continuous_const⟩,
    fun y hy => by
      show (if cubeCoe N y ∈ d.support then collapseOutside N (d.map (cubeCoe N y))
        else SphereWedge.base) = SphereWedge.base
      split_ifs with h
      · exact collapseOutside_eq_base (d.le_norm _ (mem_frontier_of_boundary d.subset_cube hy h))
      · rfl⟩

open scoped Classical in
/-- The values of the loop of cut data. -/
theorem CutData.loop_apply (d : CutData N) (y : Fin N → I) :
    d.loop y = if cubeCoe N y ∈ d.support then collapseOutside N (d.map (cubeCoe N y))
      else SphereWedge.base :=
  rfl

/-- The loop is at the base point where the map is out of the ball. -/
theorem CutData.loop_eq_base (d : CutData N) {y : Fin N → I}
    (h : cubeCoe N y ∈ d.support → 1 / 2 ≤ ‖d.map (cubeCoe N y)‖) :
    d.loop y = SphereWedge.base := by
  rw [CutData.loop_apply]
  split_ifs with hy
  · exact collapseOutside_eq_base (h hy)
  · rfl

/-- Cut data that keep out of the ball give the constant loop. -/
theorem CutData.loop_eq_const (d : CutData N) (h : ∀ y ∈ d.support, 1 / 2 ≤ ‖d.map y‖) :
    d.loop = GenLoop.const :=
  GenLoop.ext _ GenLoop.const fun _ => d.loop_eq_base (h _)

/-- Cut data with one support and a homotopy of maps out of the ball on the frontier give
homotopic loops. -/
theorem CutData.homotopic_of_family (d d' : CutData N) (hs : d'.support = d.support)
    (Φ : I × (Fin N → ℝ) → Fin N → ℝ) (hΦ : Continuous Φ)
    (h₀ : ∀ y ∈ d.support, Φ (0, y) = d.map y) (h₁ : ∀ y ∈ d.support, Φ (1, y) = d'.map y)
    (hb : ∀ t, ∀ y ∈ frontier d.support, 1 / 2 ≤ ‖Φ (t, y)‖) :
    GenLoop.Homotopic d.loop d'.loop := by
  classical
  let c : I × (Fin N → I) → I × (Fin N → ℝ) := fun p => (p.1, cubeCoe N p.2)
  have hc : Continuous c := continuous_fst.prodMk ((cubeCoe N).continuous.comp continuous_snd)
  refine ⟨⟨⟨⟨fun p => if cubeCoe N p.2 ∈ d.support then collapseOutside N (Φ (c p))
      else SphereWedge.base, ?_⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · refine Continuous.if (fun p hp => collapseOutside_eq_base (hb _ _ ?_))
      ((map_continuous _).comp (hΦ.comp hc)) continuous_const
    exact ((cubeCoe N).continuous.comp continuous_snd).frontier_preimage_subset d.support hp
  · show (if _ then _ else _) = d.loop y
    rw [CutData.loop_apply]
    split_ifs with h
    · exact congrArg _ (h₀ _ h)
    · rfl
  · show (if _ then _ else _) = d'.loop y
    rw [CutData.loop_apply, hs]
    split_ifs with h
    · exact congrArg _ (h₁ _ h)
    · rfl
  · show (if _ then _ else _) = d.loop y
    rw [show d.loop y = SphereWedge.base from d.loop.2 y hy]
    split_ifs with h
    · exact collapseOutside_eq_base (hb _ _ (mem_frontier_of_boundary d.subset_cube hy h))
    · rfl

/-- The part of cut data on one side of a hyperplane clear of the ball. -/
def CutData.restrict (d : CutData N) (H : Set (Fin N → ℝ)) (hH : IsClosed H)
    (hb : ∀ y ∈ d.support ∩ frontier H, 1 / 2 ≤ ‖d.map y‖) : CutData N where
  support := d.support ∩ H
  isClosed_support := d.isClosed_support.inter hH
  subset_cube := inter_subset_left.trans d.subset_cube
  map := d.map
  le_norm y hy := by
    rcases frontier_inter_subset _ _ hy with h | h
    · exact d.le_norm y h.1
    · exact hb y ⟨d.isClosed_support.closure_eq.subset h.1, h.2⟩

open scoped Classical in
/-- The loop of a restriction is the loop on that side and constant off it. -/
theorem CutData.restrict_loop_apply (d : CutData N) {H : Set (Fin N → ℝ)} (hH : IsClosed H)
    (hb : ∀ y ∈ d.support ∩ frontier H, 1 / 2 ≤ ‖d.map y‖) (y : Fin N → I) :
    (d.restrict H hH hb).loop y = if cubeCoe N y ∈ H then d.loop y else SphereWedge.base := by
  rw [CutData.loop_apply, CutData.loop_apply]
  by_cases h : cubeCoe N y ∈ H <;> simp [CutData.restrict, h]

open scoped Classical in
/-- A loop constant on a hyperplane is the concatenation of its two sides. -/
theorem homotopic_transAt_of_hyperplane {F G₀ G₁ : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base}
    (i : Fin N) {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hF : ∀ y : Fin N → I, (y i : ℝ) = b → F y = SphereWedge.base)
    (h₀ : ∀ y : Fin N → I, G₀ y = if (y i : ℝ) ≤ b then F y else SphereWedge.base)
    (h₁ : ∀ y : Fin N → I, G₁ y = if b ≤ (y i : ℝ) then F y else SphereWedge.base) :
    GenLoop.Homotopic F (GenLoop.transAt i G₀ G₁) := by
  let φ : ℝ → ℝ := fun t => min (2 * t) b + max (2 * t - 1 - b) 0
  let r : C(I × (Fin N → I), Fin N → I) := ⟨fun p => Function.update p.2 i
      (projIcc (0 : ℝ) 1 zero_le_one ((1 - (p.1 : ℝ)) * p.2 i + p.1 * φ (p.2 i))),
    continuous_snd.update i (continuous_projIcc.comp (by fun_prop))⟩
  refine ⟨⟨⟨F.1.comp r, fun y => congrArg F ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · show Function.update y i _ = y
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, projIcc_val,
      Function.update_eq_self]
  · show F (Function.update y i _) = GenLoop.transAt i G₀ G₁ y
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    rcases le_total (y i : ℝ) (1 / 2) with h | h
    · rw [transAt_apply_lower i _ _ h, h₀, Function.update_self,
        show φ (y i) = min (2 * (y i : ℝ)) b by
          simp only [φ]; rw [max_eq_right (by linarith), add_zero]]
      have hm : (2 * (y i : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(y i).2.1], by linarith⟩
      rw [projIcc_of_mem _ hm]
      split_ifs with hle
      · rw [min_eq_left hle, projIcc_of_mem _ hm]
      · refine hF _ ?_
        rw [Function.update_self, min_eq_right (not_le.1 hle).le, projIcc_of_mem _ ⟨hb₀, hb₁⟩]
    · rw [transAt_apply_upper i _ _ h, h₁, Function.update_self,
        show φ (y i) = max (2 * (y i : ℝ) - 1) b by
          simp only [φ]
          rw [min_eq_right (by linarith)]
          rcases le_total (2 * (y i : ℝ) - 1) b with h' | h'
          · rw [max_eq_right h', max_eq_right (by linarith), add_zero]
          · rw [max_eq_left h', max_eq_left (by linarith)]; ring]
      have hm : (2 * (y i : ℝ) - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [(y i).2.2]⟩
      rw [projIcc_of_mem _ hm]
      split_ifs with hle
      · rw [max_eq_left hle, projIcc_of_mem _ hm]
      · refine hF _ ?_
        rw [Function.update_self, max_eq_right (not_le.1 hle).le, projIcc_of_mem _ ⟨hb₀, hb₁⟩]
  · show F (r (t, y)) = F y
    obtain ⟨k, hk⟩ := hy
    by_cases hki : k = i
    · subst hki
      refine congrArg F ?_
      show Function.update y k _ = y
      have hφ : φ (y k) = y k := by
        rcases hk with e | e <;>
          simp only [φ, e, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
        · rw [min_eq_left hb₀, max_eq_right (by linarith), add_zero]
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [hφ, show (1 - (t : ℝ)) * y k + t * y k = y k by ring, projIcc_val,
        Function.update_eq_self]
    · exact (F.2 _ ⟨k, by simpa [r, Function.update_of_ne hki] using hk⟩).trans
        (F.2 y ⟨k, hk⟩).symm

end CubeLoop

end Canon

end

import Canon.Topology.ThreeManifold.TuraevViro.Growth
import Mathlib.Analysis.Complex.Circle

/-!
# Surgery along a framed link with given tubular neighbourhood

The Dehn filling of the exterior of a tubular neighbourhood along parallels of its components.
-/

noncomputable section

namespace LinkTubularNeighborhood

variable {M ι : Type*} [TopologicalSpace M] [TopologicalSpace ι]
  (N : C(ι × Circle × Metric.closedBall (0 : ℂ) 1, M)) (hN : Function.Injective N)

/-- The exterior of a tubular neighbourhood: the complement of the open tubes. -/
def exterior : Set M := (N '' {p | ‖(p.2.2 : ℂ)‖ < 1})ᶜ

/-- The attaching map of the solid torus of the component `i`: `(z, w) ↦ N (i, w, z · f i w)`,
so that the parallel `w ↦ f i w` is the image of a meridian. -/
def surgeryGluing (f : ι → C(Circle, Circle)) (i : ι) : C(Circle × Circle, exterior N) where
  toFun p := ⟨N (i, p.2, ⟨(p.1 * f i p.2 : Circle), by
    simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]⟩), by
    rintro ⟨q, hq, hqe⟩
    obtain rfl := hN hqe
    exact (Circle.norm_coe _).not_lt hq⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (N.continuous.comp ?_) _
    refine continuous_const.prodMk (continuous_snd.prodMk (Continuous.subtype_mk ?_ _))
    exact continuous_subtype_val.comp
      (continuous_fst.mul ((f i).continuous.comp continuous_snd))

/-- The space obtained by Dehn surgery along the link with tubular neighbourhood `N` and framing
given by the parallels `f`: the exterior with a solid torus attached along each component. No
extended structure is recorded. -/
def dehnSurgery (f : ι → C(Circle, Circle)) : Type _ := DehnFilling (surgeryGluing N hN f)

end LinkTubularNeighborhood

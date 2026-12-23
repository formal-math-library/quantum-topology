import Canon.Other.Proofs.Lemmas.Topology.TileCocycle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Extending local gauges across a simply connected wall

Let a simply connected space `Y` be embedded in a space with a product neighbourhood `Y × ℝ`.
Local gauges off the wall `Y × {0}` are, on each side of it, one function. Read in this function
the two sides form one more gauge, so the gauges extend over the whole space.

## Main results

* `Canon.simplyConnectedSpace_prod`: a product of simply connected spaces is simply connected.
* `Canon.LocalGauges.exists_extension_wall`: the extension.
-/

noncomputable section

open Topology Filter Set

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A product of simply connected spaces is simply connected. -/
theorem simplyConnectedSpace_prod {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Y]
    [SimplyConnectedSpace Z] : SimplyConnectedSpace (Y × Z) := by
  refine simply_connected_iff_paths_homotopic.2 ⟨inferInstance, fun a b => ⟨fun p q => ?_⟩⟩
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk p),
    ← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk q),
    Subsingleton.elim (Path.Homotopic.projLeft (Path.Homotopic.Quotient.mk p))
      (Path.Homotopic.projLeft (Path.Homotopic.Quotient.mk q)),
    Subsingleton.elim (Path.Homotopic.projRight (Path.Homotopic.Quotient.mk p))
      (Path.Homotopic.projRight (Path.Homotopic.Quotient.mk q))]

variable [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {G : Type*} [Group G] {ι : Type*}

/-- Gauges on an open cover of the complement of a simply connected wall with a product
neighbourhood extend by one gauge on that neighbourhood to gauges of the whole space. -/
theorem LocalGauges.exists_extension_wall {e : Y × ℝ → X} (he : IsOpenEmbedding e)
    (base : ι → Set X) (hbase : ∀ i, IsOpen (base i))
    (hsub : ∀ i, Disjoint (base i) (e '' (univ ×ˢ {0})))
    (hcov : ∀ x, x ∉ e '' (univ ×ˢ ({0} : Set ℝ)) → ∃ i, x ∈ base i) (gauge : ι → X → G)
    (hgauge : ∀ i j, ∀ x ∈ base i ∩ base j, ∀ᶠ y in 𝓝 x,
      gauge i y * (gauge j y)⁻¹ = gauge i x * (gauge j x)⁻¹) :
    ∃ L : LocalGauges X G (Option ι),
      (∀ i, L.baseSet (some i) = base i) ∧ ∀ i, L.gauge (some i) = gauge i := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨⟨fun o => o.elim univ base, fun o => by cases o <;> simp,
      fun x => isEmptyElim x, fun o => o.elim 1 gauge,
      fun _ _ x => isEmptyElim x⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y₀⟩ : Nonempty Y := PathConnectedSpace.nonempty
  have hoff : ∀ (y : Y) (t : ℝ), t ≠ 0 → e (y, t) ∉ e '' (univ ×ˢ ({0} : Set ℝ)) := by
    rintro y t ht ⟨q, ⟨-, hq⟩, heq⟩
    obtain rfl : q = (y, t) := he.injective heq
    exact ht hq
  -- the gauges on one side
  have side : ∀ J : Set ℝ, IsOpen J → Convex ℝ J → J.Nonempty → (0 : ℝ) ∉ J →
      ∃ s : Y × ℝ → G, ∀ i, ∀ q ∈ univ ×ˢ J, e q ∈ base i → ∀ᶠ q' in 𝓝 q,
        s q' * (gauge i (e q'))⁻¹ = s q * (gauge i (e q))⁻¹ := by
    intro J hJo hJc hJn hJ0
    have := hJo.locallyPathConnectedSpace
    have := hJc.contractibleSpace hJn
    have := simplyConnectedSpace_prod (Y := Y) (Z := J)
    let f : C(Y × J, X) := ⟨fun q => e (q.1, q.2), he.continuous.comp (by fun_prop)⟩
    let L : LocalGauges (Y × J) G ι :=
      { baseSet := fun i => f ⁻¹' base i
        isOpen_baseSet := fun i => (hbase i).preimage f.continuous
        exists_mem := fun q => hcov _ (hoff q.1 q.2 fun h => hJ0 (h ▸ q.2.2))
        gauge := fun i q => gauge i (f q)
        eventually_eq := fun i j q hq =>
          f.continuous.continuousAt.eventually (hgauge i j (f q) hq) }
    obtain ⟨s, hs⟩ := L.exists_global
    refine ⟨fun q => if h : q.2 ∈ J then s (q.1, ⟨q.2, h⟩) else 1, fun i q hq hi => ?_⟩
    have hm : map (Prod.map id (Subtype.val : J → ℝ)) (𝓝 (q.1, ⟨q.2, hq.2⟩)) = 𝓝 q := by
      exact ((IsOpenEmbedding.id).prodMap hJo.isOpenEmbedding_subtypeVal).map_nhds_eq _
    rw [← hm, eventually_map]
    filter_upwards [hs i (q.1, ⟨q.2, hq.2⟩) hi] with r hr
    simpa [hq.2, f, L, Prod.map] using hr
  obtain ⟨sp, hsp⟩ := side (Ioi 0) isOpen_Ioi (convex_Ioi _) ⟨1, mem_Ioi.2 one_pos⟩
    (by simp)
  obtain ⟨sm, hsm⟩ := side (Iio 0) isOpen_Iio (convex_Iio _)
    ⟨-1, mem_Iio.2 (by norm_num)⟩ (by simp)
  let σ : Y × ℝ → G := fun q => if 0 < q.2 then sp q else sm q
  have : Nonempty (Y × ℝ) := ⟨(y₀, 0)⟩
  let g : X → G := fun x => σ (Function.invFun e x)
  have hcomp : ∀ i, ∀ x ∈ range e ∩ base i, ∀ᶠ y in 𝓝 x,
      g y * (gauge i y)⁻¹ = g x * (gauge i x)⁻¹ := by
    rintro i _ ⟨⟨q, rfl⟩, hi⟩
    have hne : q.2 ≠ 0 := fun h =>
      disjoint_left.1 (hsub i) hi ⟨q, ⟨mem_univ _, h⟩, rfl⟩
    rw [← he.map_nhds_eq, eventually_map]
    simp only [g, Function.leftInverse_invFun he.injective _]
    rcases hne.lt_or_gt with h | h
    · filter_upwards [hsm i q ⟨mem_univ _, h⟩ hi,
        (isOpen_Iio.preimage continuous_snd).mem_nhds h] with r hr hr'
      simpa [σ, not_lt.2 h.le, not_lt.2 (le_of_lt (show r.2 < 0 from hr'))] using hr
    · filter_upwards [hsp i q ⟨mem_univ _, h⟩ hi,
        (isOpen_Ioi.preimage continuous_snd).mem_nhds h] with r hr hr'
      simpa [σ, h, show 0 < r.2 from hr'] using hr
  refine ⟨⟨fun o => o.elim (range e) base, fun o => ?_, fun x => ?_,
    fun o => o.elim g gauge, fun o o' x hx => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · cases o
    exacts [he.isOpen_range, hbase _]
  · by_cases h : x ∈ e '' (univ ×ˢ ({0} : Set ℝ))
    · exact ⟨none, image_subset_range _ _ h⟩
    · obtain ⟨i, hi⟩ := hcov x h
      exact ⟨some i, hi⟩
  · rcases o with - | i <;> rcases o' with - | j
    · exact Eventually.of_forall fun y => by simp
    · exact hcomp j x hx
    · filter_upwards [hcomp i x ⟨hx.2, hx.1⟩] with y hy
      simpa [mul_inv_rev] using congrArg (·⁻¹) hy
    · exact hgauge i j x hx

end Canon

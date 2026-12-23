import Canon.Other.Proofs.Lemmas.Manifold.Bordism.Cycle
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties
import Canon.Other.Proofs.Lemmas.Topology.CupRelative
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology

/-!
# Cochains of a bordism that vanish in its collars

A first cohomology class of a bordism that vanishes on the boundary is represented by a cocycle
that vanishes on every simplex in the collars below height one. For two such cocycles on a surface with boundary
the cup product has one value on all chains that represent the fundamental class away from the
collars, and it depends only on the two classes.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The boundary manifolds in the bordism, as the zero section of the two collars. -/
def boundaryInclusion : C(X.carrier ⊕ Y.carrier, W.carrier) :=
  W.collars.comp ⟨fun z ↦ (z, 0), continuous_id.prodMk continuous_const⟩

/-- A cochain is zero on the simplices that lie in the collars below height one. -/
def IsCollarNull {n : ℕ} (a : SingularSimplex W.carrier n → ℝ) : Prop :=
  ∀ σ : SingularSimplex W.carrier n, range σ ⊆ (W.away 1)ᶜ → a σ = 0

variable {W}

theorem IsCollarNull.add {n : ℕ} {a b : SingularSimplex W.carrier n → ℝ} (ha : W.IsCollarNull a)
    (hb : W.IsCollarNull b) : W.IsCollarNull (a + b) := fun σ h ↦ by simp [ha σ h, hb σ h]

theorem IsCollarNull.smul {n : ℕ} {a : SingularSimplex W.carrier n → ℝ} (r : ℝ)
    (ha : W.IsCollarNull a) : W.IsCollarNull (r • a) := fun σ h ↦ by simp [ha σ h]

theorem IsCollarNull.evalChain_eq_zero {n : ℕ} {a : SingularSimplex W.carrier n → ℝ}
    (ha : W.IsCollarNull a) {c : singularChains W.carrier n}
    (hc : c ∈ chainsWithin (W.away 1)ᶜ n) : evalChain a c = 0 :=
  evalChain_eq_zero_of_null ha hc

variable (W)

theorem compl_away_subset (r : ℝ) : (W.away r)ᶜ ⊆ range W.collars := by
  rw [away, compl_compl]
  exact image_subset_range _ _

/-- A class that vanishes on the boundary has a representative that vanishes in the collars. -/
theorem exists_isCollarNull_isRepresentedBy {u : RealFirstCohomology W.carrier}
    (hu : RealFirstCohomology.map W.boundaryInclusion u = 0) :
    ∃ a, u.IsRepresentedBy a ∧ W.IsCollarNull a := by
  let π : C((X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1, X.carrier ⊕ Y.carrier) :=
    ⟨Prod.fst, continuous_fst⟩
  have hh : W.collars.Homotopic (W.boundaryInclusion.comp π) := by
    refine ⟨{ toFun := fun q ↦ W.collars (q.2.1, Manifold.halfLineMk
                ((1 - (q.1 : ℝ)) * Manifold.halfLineCoord q.2.2))
              continuous_toFun := W.collars.continuous.comp
                ((continuous_fst.comp continuous_snd).prodMk
                  (Manifold.continuous_halfLineMk.comp
                    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                      (Manifold.continuous_halfLineCoord.comp
                        (continuous_snd.comp continuous_snd)))))
              map_zero_left := fun q ↦ ?_
              map_one_left := fun q ↦ ?_ }⟩
    · simp
    · simp [boundaryInclusion, π, Manifold.halfLineMk_of_nonpos]
  have hmap : RealFirstCohomology.map W.collars u = 0 := AddMonoidHom.ext fun x ↦ by
    have e := congrArg u ((Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hh x).trans
      (singularHomologyMap_comp W.boundaryInclusion π x))
    exact e.trans (DFunLike.congr_fun hu _)
  obtain ⟨a, ha, na⟩ := exists_isRepresentedBy_null W.isOpenEmbedding_collars.isEmbedding hmap
  exact ⟨a, ha, fun σ hσ ↦ na σ (hσ.trans (W.compl_away_subset 1))⟩

/-- A chain represents the fundamental class away from the collars: its boundary lies in the
collars below height one and it has the local class at every point outside them. -/
def IsClassAway (c : singularChains W.carrier (d + 1)) : Prop :=
  IsCycleAway (W.away 1) c ∧ ∀ x ∈ W.away 1, HasLocalOrientationClass W.orientation x c

theorem exists_isClassAway : ∃ c, W.IsClassAway c :=
  exists_isCycleAway_hasLocalClasses W.orientation (finrank_collarModel d)
    (W.isClosed_away 1).isCompact fun _ ↦ W.isInteriorPoint_of_mem_away one_pos

/-- A relative fundamental cycle represents the fundamental class away from the collars. -/
theorem isClassAway_of_isFundamentalCycle {c : singularChains W.carrier (d + 1)}
    (hc : IsFundamentalCycle W.orientation c) : W.IsClassAway c := by
  refine ⟨chainsWithin_mono (A := (collarModel d).boundary W.carrier) (B := (W.away 1)ᶜ)
    (fun w hw (h : w ∈ W.away 1) ↦ ?_) hc.1, fun x hx ↦ ?_⟩
  · exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).1
      (W.isInteriorPoint_of_mem_away one_pos h) hw
  · obtain ⟨σ, s, b, hσ, hb⟩ := hc.2 x (W.isInteriorPoint_of_mem_away one_pos hx)
    exact ⟨σ, s, hσ, b, hb⟩

end Bordism

namespace Bordism

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y}

theorem IsClassAway.boundary_mem {c : singularChains W.carrier 2} (hc : W.IsClassAway c) :
    singularBoundary W.carrier 1 c ∈ chainsWithin (W.away 1)ᶜ 1 :=
  hc.1

/-- The cup product of cocycles that vanish in the collars has one value on all the chains that
represent the fundamental class away from the collars. -/
theorem evalChain_cup_classAway_eq {c c' : singularChains W.carrier 2} (hc : W.IsClassAway c)
    (hc' : W.IsClassAway c') {a b : SingularSimplex W.carrier 1 → ℝ} (ha : IsRealOneCocycle a)
    (hb : IsRealOneCocycle b) (ha' : W.IsCollarNull a) :
    evalChain (realCupCochain a b) c = evalChain (realCupCochain a b) c' := by
  obtain ⟨w, hw⟩ := W.isTopExact_away one_pos 2 (c - c') le_rfl
    (by rw [isCycleAway_succ, map_sub]; exact sub_mem hc.1 hc'.1)
    fun _ x hx ↦ (hc.2 x hx).isNullAway_sub (W.isInteriorPoint_of_mem_away one_pos hx) (hc'.2 x hx)
  have hF : W.IsCollarNull (realCupCochain a b) := fun σ hσ ↦ by
    rw [realCupCochain, ha' _ ((range_comp_subset_range _ σ).trans hσ), zero_mul]
  have e := hF.evalChain_eq_zero hw
  rw [map_sub, evalChain_realCupCochain_boundary ha hb, sub_zero, map_sub, sub_eq_zero] at e
  exact e

/-- The cup product on such a chain depends only on the two classes. -/
theorem evalChain_cup_congr {c : singularChains W.carrier 2} (hc : W.IsClassAway c)
    {u v : RealFirstCohomology W.carrier} {a a' b b' : SingularSimplex W.carrier 1 → ℝ}
    (ha : u.IsRepresentedBy a) (ha' : u.IsRepresentedBy a') (hb : v.IsRepresentedBy b)
    (hb' : v.IsRepresentedBy b') (na' : W.IsCollarNull a') (nb : W.IsCollarNull b) :
    evalChain (realCupCochain a b) c = evalChain (realCupCochain a' b') c :=
  evalChain_cup_congr_of_null hc.boundary_mem ha ha' hb hb' na' nb

/-- The cup product of cocycles that vanish in the collars is skew-symmetric. -/
theorem evalChain_cup_swap {c : singularChains W.carrier 2} (hc : W.IsClassAway c)
    {a b : SingularSimplex W.carrier 1 → ℝ} (ha : IsRealOneCocycle a) (hb : IsRealOneCocycle b)
    (na : W.IsCollarNull a) :
    evalChain (realCupCochain b a) c = -evalChain (realCupCochain a b) c := by
  have n : W.IsCollarNull fun σ : SingularSimplex W.carrier 1 => a σ * b σ :=
    fun σ hσ ↦ by simp [na σ hσ]
  have e : evalChain (realCupCochain a b) + evalChain (realCupCochain b a) =
      -(evalChain fun σ : SingularSimplex W.carrier 1 => a σ * b σ).comp
        (singularBoundary W.carrier 1) := by
    refine singularChains_addHom_ext fun σ => ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
      σ.singularBoundary_eq_edge, map_add, map_sub, evalChain_toChain, realCupCochain,
      SingularSimplex.face_two_eq_edge, SingularSimplex.face_zero_eq_edge]
    rw [ha σ, hb σ]
    ring
  have := DFunLike.congr_fun e c
  simp only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
    n.evalChain_eq_zero hc.boundary_mem, neg_zero] at this
  linarith

end Bordism

end Canon

end
